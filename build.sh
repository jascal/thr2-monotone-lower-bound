#!/bin/bash
# Builds the whole development with plain `lean` (core Lean v4.36.0, no Mathlib, no lake needed): one module at a time in dependency order,
# 1.5 GB memory cap per module when systemd-run is available, 300 s timeout each. Output: build/<Module path>.olean.
# Then greps for forbidden tokens and prints the `#print axioms` lines of the checks (every one must list only propext, Classical.choice, Quot.sound).
# Usage: LEAN=/path/to/lean ./build.sh        (default: `lean` on PATH, e.g. from elan with the toolchain in lean-toolchain)
cd "$(dirname "$0")"; mkdir -p build/Circuits build/Bound build/Audit
LEAN=${LEAN:-lean}
ORDER="Circuits.Defs Audit.Malformed Bound.Prop1 Circuits.Restrict Circuits.Elim Circuits.Helpers Circuits.Main1 Circuits.Main2 Circuits.Tight1 Circuits.Tight2 Circuits.Tight3 Bound.Basic Bound.Struct Bound.Fan1 Bound.Atoms Bound.Sums Bound.Ident Bound.Inject Bound.Forced Bound.Count10 Bound.Slots Bound.Classes Bound.Surgery Bound.Twin1 Bound.Twin2 Bound.Twin3 Bound.Cube Bound.CountA Bound.CountB Bound.CountC Bound.CountF Bound.Count Bound.Final Bound.TwinFree Bound.General Bound.Closed Bound.Formula9 Circuits.Upper1 Circuits.Upper2 Circuits.Upper3 Circuits.Upper4 Circuits.Upper5 Circuits.Merge1 Circuits.Merge2 Circuits.Merge3 Bound.Growth Bound.Multipartite Bound.GraphFunctions Bound.Stability Bound.Amo Bound.Clique Bound.Grid Bound.StabilityCor Bound.AllN Bound.CoverUpper Bound.Relevant Bound.AmoUp Bound.AmoCheck Bound.AmoCheckMain Bound.AmoMultipartite Bound.AmoLowerDefs Bound.AmoLowerRestrict Bound.AmoLowerSingle Bound.AmoLowerPrime Bound.AmoLowerReduce Bound.AmoLowerRegular Bound.AmoLowerEdges Bound.AmoLowerPins Bound.AmoLowerGraph Bound.AmoLowerCount Bound.AmoLower Bound.T2Build1 Bound.T2Build2 Bound.T2Build3 Bound.T2Build4 Bound.T2Build5 Bound.T2Build6 Bound.T2Build7 Bound.T2Build8 Bound.T2Build9 Bound.T2Build10 Bound.T2Build11 Bound.T2Build12 Bound.T2BuildMain Bound.T2Nested1 Bound.T2Nested2 Bound.T2Nested3 Bound.T2Nested4 Bound.T2NestedMain Bound.T2Sharp Bound.T2Nested5 Bound.T2Dp Bound.T2DpMain Bound.T2NestedOr Bound.T2DpOr1 Bound.T2DpOr2 Bound.T2DpOr3 Bound.T2DpOr4 Bound.T2DpOr5 Bound.T2DpOr6 Bound.T2DpOrBig"
if command -v systemd-run >/dev/null 2>&1; then CAP="systemd-run --user --scope -q -p MemoryMax=1500M"; else CAP=""; fi
run() { LEAN_PATH=build nice -n 19 $CAP timeout 300 $LEAN "$@"; }
for m in $ORDER; do
  f=${m//.//}.lean
  run -o build/${m//.//}.olean $f 2>&1 | head -30
  [ -f build/${m//.//}.olean ] || { echo "FAILED $m"; exit 1; }
done
if grep -rn -E "sorry|native_decide|admit|^axiom|unsafe|implemented_by" --include=*.lean Circuits Bound Audit | grep -v "^Audit/Axioms" | grep -v -E "^\S+:[0-9]+:\s*(--|/-)" ; then echo "FORBIDDEN TOKEN FOUND (see lines above; comments mentioning the words are fine, check by hand)"; fi
echo "=== axiom checks ==="
for c in AxiomsBound AxiomsCircuits AxiomsT2Build AxiomsT2Nested AxiomsT2Dp AxiomsT2DpOr; do run Audit/$c.lean 2>&1 | head -300; done | tee build/axioms.txt | grep -v -E "depends on axioms: \[propext, Classical.choice, Quot.sound\]|does not depend on any axioms" | head -20
echo "axiom lines: $(grep -c 'depends on axioms' build/axioms.txt) (+ $(grep -c 'does not depend' build/axioms.txt) with no axioms)"
echo "distinct axioms used: $(grep 'depends on axioms' build/axioms.txt | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | sort -u | tr '\n' ' ')   (allowed: propext Classical.choice Quot.sound)"
echo "BUILD DONE"

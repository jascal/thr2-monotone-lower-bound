"""Validation of nested_dp.cpp against nested_indep.py (the independent cost/placement code of the previous job).
 A. lemma check: for m <= MA every list Q (parts <= m+1, length <= 5, sum <= SA) with m <= cap Q has the same used
    sizes as some tight list (all_tight_lists), i.e. tight lists exhaust the multi options.
 B. brute force: pointwise minimum over ALL options for m <= MB1 (every ordered tight list from all_tight_lists)
    and m <= MB2 (tight lists in the canonical form (first, sorted middle, last) and all 2-part lists);
    compare N0, N1 with the DP; same for min G (every Q, part cost = paper scost).
 C. table check: evaluate the DP's dumped choice table with cost_choice for all m <= MC: equals the DP value.
"""
import sys, csv
from nested_indep import *
pre = sys.argv[1]; MA, MB1, MB2, MC = map(int, sys.argv[2:6])
rows = {int(r['n']): r for r in csv.DictReader(open(pre + '.csv'))}
# ---- A
tight = {m: set(all_tight_lists(m)) for m in range(2, MB1 + 1)}
def all_lists(maxpart, maxlen, maxsum):
    def rec(Q, s):
        if len(Q) >= 2: yield tuple(Q)
        if len(Q) < maxlen:
            for q in range(1, min(maxpart, maxsum - s) + 1): yield from rec(Q + [q], s + q)
    yield from rec([], 0)
na = 0
for m in range(2, MA + 1):
    tu = {tuple(used_sizes(m, Q)) for Q in tight[m]}
    for Q in all_lists(m + 1, 5, 2 * m + 3):
        if capacity(Q) < m: continue
        u = tuple(used_sizes(m, Q)); na += 1
        assert u in tu and u in tight[m], (m, Q, u)
print('A: %d lists (m <= %d): used sizes always a tight list' % (na, MA))
# ---- B
def partitions(n, mx):
    if n == 0: yield (); return
    for a in range(min(n, mx), 0, -1):
        for r in partitions(n - a, a): yield (a,) + r
def canon_lists(m):
    out = set()
    for a in range(1, m + 1):
        for b in range(1, m + 1):
            if a * b >= m: out.add((a, b))
            if a * b >= m and (a - 1) * b >= m: break
    for q0 in range(1, m + 1):
        for M in range(1, m // q0 + 1):
            for mid in partitions(M, M):
                for ql in range(1, m - q0 * M + 1):
                    out.add((q0,) + mid + (ql,))
    return [Q for Q in out if capacity(Q) >= m and used_sizes(m, list(Q)) == list(Q)]
def scost(m, f, memo={}):
    if m <= 1: return 0
    if m <= 8: return 3 * m - 5 + f
    if (m, f) not in memo:
        b = isqrt(m - 1) + 1; a = -(-m // b)
        memo[(m, f)] = (m - a) + (m - b) + scost(a, f) + scost(b, 0) + 1
    return memo[(m, f)]
C = {(1, 0): 0, (1, 1): 0}; SC = {(k, 1): scost(k, 1) for k in range(1, MB2 + 2)}
bad = 0; nopt = 0
for m in range(2, MB2 + 1):
    lists = tight[m] if m <= MB1 else canon_lists(m)
    if m <= MB1:
        cl = set(canon_lists(m))
        assert cl <= tight[m]
        # the canonical lists reach the same minimum as all tight lists (checked below by using all of them)
    opts = [('chain',), ('split', 1)] + [('grid', b) for b in range(2, m)] + [('multi', Q) for Q in lists]
    nopt += len(opts)
    for f in (0, 1):
        vals = [cost_choice(m, f, o, C) for o in opts]
        C[(m, f)] = min(v for v in vals if v is not None)
    if m >= 3:
        g = min(v for v in (cost_choice(m, 0, ('multi', Q), SC) if max(Q) < m else None for Q in lists) if v is not None)
        g = min(g, m - 1 + scost(m, 1))            # the star Q = [m, 1]
        if g != int(rows[m]['Gmin']): bad += 1; print('G mismatch', m, g, rows[m]['Gmin'])
    if C[(m, 0)] != int(rows[m]['N0']) or C[(m, 1)] != int(rows[m]['N1']):
        bad += 1; print('N mismatch', m, C[(m, 0)], C[(m, 1)], rows[m]['N0'], rows[m]['N1'])
print('B: m <= %d (all ordered tight lists up to %d, canonical above), %d options, mismatches: %d' % (MB2, MB1, nopt, bad))
# ---- C
tab = {}
for line in open(pre + '.tab'):
    p = list(map(int, line.split()))
    if p[0] > MC: break
    tab[(p[0], p[1])] = [('chain',), ('split', 1), ('grid', p[3] if len(p) > 3 else 0), ('multi', p[3:])][p[2]]
C = {(1, 0): 0, (1, 1): 0}; badc = 0
for m in range(2, MC + 1):
    for f in (0, 1):
        v = cost_choice(m, f, tab[(m, f)], C); assert v is not None, (m, f, tab[(m, f)])
        C[(m, f)] = v
        if v != int(rows[m]['N%d' % f]): badc += 1
print('C: dumped table evaluated by cost_choice for m <= %d: mismatches %d' % (MC, badc))
gq = 0; badg = 0
for line in open(pre + '.gq'):
    p = list(map(int, line.split()))
    if p[0] > MC: break
    if p[0] < 3: continue
    Q = p[2:]; SCx = {(k, 1): scost(k, 1) for k in set(used_sizes(p[0], Q))}
    ms = used_sizes(p[0], Q); r = len(ms); h = sum(1 for x in ms if x >= 2)
    g = 2 * p[0] - sum(ms) + sum(scost(x, 1) for x in ms) + max(0, 5 * r - 13) + h + (r >= 3) - 1
    gq += 1; badg += g != p[1]
print('C: %d dumped G lists re-evaluated: mismatches %d' % (gq, badg))

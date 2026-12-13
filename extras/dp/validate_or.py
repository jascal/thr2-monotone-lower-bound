"""Validation of the nested family with the cheaper OR output (nested_indep_or.py) against the table dumped by nested_dp_f1.
 A: re-cost every table entry (m, f), m <= MAXA, with cost_choice (independent of the C++ recursion).
 B: build the circuit for the listed n (and flag), check the gate count against the csv, check the outputs on ALL inputs of
    weight 0, 1, 2 (bit-parallel; complete for constant-free monotone circuits: weight <= 1 must give 0, weight 2 must give 1,
    and for the OR output weight 1 must give 1).
usage: validate2.py PRE MAXA n1,n2,... """
import sys, csv
sys.setrecursionlimit(100000)
import nested_indep_or as ni
pre = sys.argv[1]; MAXA = int(sys.argv[2]); ns = [int(x) for x in sys.argv[3].split(',') if x]
N = {}
for row in csv.DictReader(open(pre + '.csv')): N[(int(row['n']), 0)] = int(row['N0']); N[(int(row['n']), 1)] = int(row['N1'])
N[(1, 0)] = N[(1, 1)] = 0
tab = {}
for line in open(pre + '.tab'):
    p = list(map(int, line.split())); m, f, k = p[0], p[1], p[2]
    tab[(m, f)] = ('chain',) if k == 0 else ('split', m - 1) if k == 1 else ('grid', p[3]) if k == 2 else ('multi', p[3:])
bad = 0
for m in range(2, MAXA + 1):
    for f in (0, 1):
        c = ni.cost_choice(m, f, tab[(m, f)], N)
        if c != N[(m, f)]: bad += 1; print('A mismatch', m, f, tab[(m, f)], c, N[(m, f)])
print('A: re-costed entries m = 2..%d, both flags: %d mismatches' % (MAXA, bad), flush=True)
policy = lambda m, f: tab[(m, f)]
_M = {}
def masks(n):
    """rows: 0 = all-zero, 1..n = singles, then the pairs (i, j), i < j, in lexicographic order"""
    if n not in _M:
        _M.clear()
        T = 1 + n + n * (n - 1) // 2; nb = (T + 7) // 8
        cols = [bytearray(nb) for _ in range(n)]; e1 = bytearray(nb); e2 = bytearray(nb)
        def setb(a, t): a[t >> 3] |= 1 << (t & 7)
        t = 1
        for i in range(n): setb(cols[i], t); setb(e1, t); t += 1
        for i in range(n):
            ci = cols[i]
            for j in range(i + 1, n):
                setb(ci, t); setb(cols[j], t); setb(e1, t); setb(e2, t); t += 1
        assert t == T
        _M[n] = ([int.from_bytes(c, 'little') for c in cols], int.from_bytes(e1, 'little'), int.from_bytes(e2, 'little'))
    return _M[n]
def check(n, f):
    net = ni.Net(n); z, w = ni.emit(net, list(range(n)), f, policy)
    if len(net.gates) != N[(n, f)]: return 'count %d != %d' % (len(net.gates), N[(n, f)])
    cols, exp1, exp2 = masks(n); val = list(cols)
    for op, u, v in net.gates: val.append(val[u] & val[v] if op == 'and' else val[u] | val[v])
    if val[w] != exp2: return 'thr2 wrong'
    if f and val[z] != exp1: return 'or wrong'
    return None
nb = 0
for n in ns:
    for f in (0, 1):
        e = check(n, f)
        if e: nb += 1; print('B FAIL', n, f, e, flush=True)
print('B: %d values of n, both flags, all inputs of weight <= 2: %d failures; n = %s' % (len(ns), nb, ns if len(ns) <= 40 else str(ns[:20]) + '...'), flush=True)

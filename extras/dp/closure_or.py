"""Closure (feasible_up, feasible_down, feasible_grid) of: repo sources (min G, 3n-5, 3n-6), + old nested optimum, + nested optimum
with the cheaper OR output of a multipartite block.  usage: closure2.py old.csv new.csv TOP REPORT"""
import sys, numpy as np
old = np.loadtxt(sys.argv[1], delimiter=',', skiprows=1, dtype=np.int64); new = np.loadtxt(sys.argv[2], delimiter=',', skiprows=1, dtype=np.int64)
TOP = int(sys.argv[3]); REP = int(sys.argv[4])
pad = lambda col: np.concatenate([[10**9] * 2, col])[:TOP + 1]
N0o, G, N0n = pad(old[:, 1]), pad(old[:, 3]), pad(new[:, 1])
assert (pad(new[:, 3]) == G).all()
def close(b):
    b = b.copy()
    while True:
        o = b.copy()
        for i in range(4, TOP + 1):
            if b[i-1] + 3 < b[i]: b[i] = b[i-1] + 3
        for i in range(TOP - 1, 2, -1):
            if b[i+1] - 2 < b[i]: b[i] = b[i+1] - 2
        for x in range(3, int(TOP ** 0.5) + 1):
            ys = np.arange(x, TOP // x + 1); v = 2 * x * ys - x - ys + b[x] + b[ys] + 1
            b[x * ys] = np.minimum(b[x * ys], v)
        if (o == b).all(): return b
i = np.arange(TOP + 1); src = np.minimum(G, np.where(i >= 9, 3*i - 6, 3*i - 5)); src[:3] = 10**9
R = close(src); A = close(np.minimum(src, N0o)); B = close(np.minimum(src, N0n))
assert (B <= A).all()
gain = (A - B)[:REP + 1]; imp = [int(n) for n in range(3, REP + 1) if gain[n] > 0]
print('n <= %d: new closed bound below old closed bound at %d values; first 40: %s' % (REP, len(imp), imp[:40]))
for lo, hi in [(3, 401), (401, 1001), (1001, 3001), (3001, 10001), (10001, REP + 1)]:
    g = gain[lo:hi]
    if len(g): print('n in [%d,%d): improved %d of %d; gain histogram %s' % (lo, hi, int((g > 0).sum()), len(g), dict(zip(*[x.tolist() for x in np.unique(g, return_counts=True)]))))
direct = [n for n in imp if N0n[n] == B[n]]
print('attained directly by a table (no step): %d; first 30: %s' % (len(direct), direct[:30]))
with open('closure2.csv', 'w') as fh:
    fh.write('n,minG,old_nestedN0,new_nestedN0,repo_closed,old_all_closed,new_all_closed\n')
    for n in range(3, REP + 1): fh.write('%d,%d,%d,%d,%d,%d,%d\n' % (n, G[n], N0o[n], N0n[n], R[n], A[n], B[n]))

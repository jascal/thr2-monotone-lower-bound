"""Best-known feasible sizes for n <= LIM after closing under the repository's step theorems.
 sources  : min_Q G(n,Q) (t2_upper, exact minimum from the DP), 3n-5 (chain), 3n-6 for n >= 9 (feasible_3n_minus_6)
 steps    : feasible_up   best(n+1) <= best(n) + 3 ;  feasible_down  best(n) <= best(n+1) - 2
 optional : feasible_grid best(a*b) <= 2ab - a - b + best(a) + best(b) + 1   (a, b >= 2)
 'repo'   = closure of the sources;  'all' = closure of the sources plus the nested optimum N0(n).
 The closure is computed on n <= TOP (TOP >> LIM so that feasible_down from above is not cut off)."""
import sys, csv, numpy as np
a = np.loadtxt(sys.argv[1], delimiter=',', skiprows=1, dtype=np.int64); LIM = int(sys.argv[2]); TOP = int(sys.argv[3])
n, N0, G = a[:, 0], a[:, 1], a[:, 3]
def close(base, grid):
    b = base.copy()
    while True:
        old = b.copy()
        for i in range(4, TOP + 1): b[i] = min(b[i], b[i - 1] + 3)          # up (from n >= 3)
        for i in range(TOP - 1, 2, -1): b[i] = min(b[i], b[i + 1] - 2)      # down
        if grid:
            for x in range(3, int(TOP ** 0.5) + 1):
                ys = np.arange(x, TOP // x + 1)
                v = 2 * x * ys - x - ys + b[x] + b[ys] + 1
                b[x * ys] = np.minimum(b[x * ys], v)
        if (old == b).all(): return b
src = np.full(TOP + 2, 10 ** 9, dtype=np.int64)
for i in range(3, TOP + 1):
    src[i] = min(G[i - 2], 3 * i - 5, 3 * i - 6 if i >= 9 else 10 ** 9)
nest = src.copy(); nest[3:TOP + 1] = np.minimum(nest[3:TOP + 1], N0[1:TOP - 1])
assert n[1] == 3
for grid in (False, True):
    R = close(src, grid)[:TOP + 1]; A = close(nest, grid)[:TOP + 1]
    imp = [i for i in range(3, LIM + 1) if A[i] < R[i]]
    print('grid composition %s: n <= %d where the nested optimum improves the closed bound: %d values' % (grid, LIM, len(imp)))
    print('  ', [(i, int(R[i]), int(A[i])) for i in imp])
    direct = [i for i in imp if N0[i - 2] == A[i]]
    print('   of these attained directly by a nested table (no step):', direct)
    raw = [i for i in range(3, LIM + 1) if N0[i - 2] < G[i - 2]]
    print('   n <= %d with N0 < min G (before closure): %d; closed repo bound below min G at %d values; closed repo == min(G,3n-5,3n-6) at %d' % (
        LIM, len(raw), sum(1 for i in range(3, LIM + 1) if R[i] < G[i - 2]), sum(1 for i in range(3, LIM + 1) if R[i] == src[i])))
    if grid:
        with open('closure_%d.csv' % LIM, 'w') as fh:
            fh.write('n,minG,nestedN0,repo_closed,all_closed\n')
            for i in range(3, LIM + 1): fh.write('%d,%d,%d,%d,%d\n' % (i, G[i - 2], N0[i - 2], R[i], A[i]))
    big = [i for i in range(3, TOP // 2) if A[i] < R[i]]
    print('   up to %d: %d values improve; first few beyond %d: %s' % (TOP // 2, len(big), LIM, [i for i in big if i > LIM][:10]))

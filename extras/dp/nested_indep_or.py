"""Independent implementation of the nested threshold-2 gate-list family (written 2026-12-12 from the
description in README_NEXT.md and the Lean definitions of the multipartite placement; shares no code with
t2_next_20261212/lower_order/newfam.py or gfamily.py).

Block on a wire list X of length m, flag f (f = 1: also deliver the OR of X):
  chain          : 3m - 5 + f gates                       (m >= 2)
  split k        : blocks (with OR) on X[:k], X[k:], AND of the two ORs, ORs:  C(k,1)+C(m-k,1)+1+[k>=2]+[m-k>=2]+f
  grid b         : b columns, a = ceil(m/b) rows (2 <= b < m): row ORs, column ORs, block(f) on rows,
                   block(0) on columns, 1 OR:  (m-a)+(m-b)+C(a,f)+C(b,0)+1
  multi Q        : wire t sits on edge number t of the complete multipartite graph with part sizes Q
                   (blocks of part pairs (k,l), k<l, lexicographic; inside a block row-major);
                   vertex ORs (2m - V), block (with OR) per live part, threshold-3 counter on the r part ORs
                   (5r-13 gates for r >= 3, none otherwise; + min(r-1,2) when f, giving the OR of everything),
                   final OR chain over the h part thresholds and the counter output (h + [r>=3] - 1).
The paper/Lean family G(n,Q) is: top level multi Q, parts by 'chain' below 9 wires and by the grid with
b = isqrt(m-1)+1 from 9 wires on.
"""
import itertools, sys
from math import isqrt

# ------------------------------------------------------------ placement
def edge_ends(Q, t):
    p = len(Q)
    for k in range(p):
        for l in range(k + 1, p):
            s = Q[k] * Q[l]
            if t < s: return (k, t // Q[l], l, t % Q[l])
            t -= s
    return None

def capacity(Q):
    s = sum(Q); return (s * s - sum(q * q for q in Q)) // 2

def vertex_lists(m, Q):
    """live parts; each a list of nonempty incident-input lists (by vertex)"""
    inc = {}
    for t in range(m):
        k, i, l, j = edge_ends(Q, t)
        inc.setdefault((k, i), []).append(t); inc.setdefault((l, j), []).append(t)
    out = []
    for k in range(len(Q)):
        P = [inc[(k, i)] for i in range(Q[k]) if (k, i) in inc]
        if P: out.append(P)
    return out

def used_sizes(m, Q):
    """sizes of the live parts, by block arithmetic (no enumeration of inputs)"""
    p = len(Q); u = [0] * p; rem = m
    for k in range(p):
        for l in range(k + 1, p):
            if rem == 0: break
            h = min(rem, Q[k] * Q[l]); rem -= h
            u[k] = max(u[k], -(-h // Q[l])); u[l] = max(u[l], min(h, Q[l]))
    assert rem == 0
    return [x for x in u if x]

# ------------------------------------------------------------ costs
def t3cost(r, f): return max(0, 5 * r - 13) + ((1 if r >= 2 else 0) if f else 0)   # CHANGED: with f, OR of the first r-1 part ORs (r >= 3); r = 2 as before

def cost_choice(m, f, ch, C):
    """cost of option ch on m wires given the table C[(m', f')] of sub-block costs; None if not applicable"""
    kind = ch[0]
    if m == 1: return 0
    if kind == 'chain': return 3 * m - 5 + f
    if kind == 'split':
        k = ch[1]
        if not (1 <= k < m): return None
        return C[(k, 1)] + C[(m - k, 1)] + 1 + (k >= 2) + (m - k >= 2) + f
    if kind == 'grid':
        b = ch[1]
        if not (2 <= b < m): return None
        a = -(-m // b)
        return (m - a) + (m - b) + C[(a, f)] + C[(b, 0)] + 1
    Q = ch[1]
    if capacity(Q) < m: return None
    ms = used_sizes(m, Q); r = len(ms); h = sum(1 for x in ms if x >= 2)
    if max(ms) >= m: return None          # a part as large as the block itself (a star): not a reduction
    return 2 * m - sum(ms) + sum(C[(x, 1)] for x in ms) + t3cost(r, f) + h + (r >= 3) - 1

# ------------------------------------------------------------ emitter
class Net:
    def __init__(self, n): self.n = n; self.gates = []
    def gate(self, op, u, v):
        assert op in ('and', 'or') and 0 <= u < self.n + len(self.gates) and 0 <= v < self.n + len(self.gates)
        self.gates.append((op, u, v)); return self.n + len(self.gates) - 1
    def orchain(self, ws):
        acc = ws[0]
        for w in ws[1:]: acc = self.gate('or', acc, w)
        return acc

def emit(net, X, f, policy):
    """returns (or_wire or None, thr2_wire or None). policy(m, f) -> option."""
    m = len(X)
    if m == 1: return X[0], None
    ch = policy(m, f); kind = ch[0]
    if kind == 'chain':
        z = X[0]; w = None
        for i in range(1, m):
            h = net.gate('and', z, X[i])
            w = h if w is None else net.gate('or', w, h)
            if f or i < m - 1: z = net.gate('or', z, X[i])
        return (z if f else None), w
    if kind == 'split':
        k = ch[1]
        z1, w1 = emit(net, X[:k], 1, policy); z2, w2 = emit(net, X[k:], 1, policy)
        w = net.gate('and', z1, z2)
        if w1 is not None: w = net.gate('or', w1, w)
        if w2 is not None: w = net.gate('or', w2, w)
        return (net.gate('or', z1, z2) if f else None), w
    if kind == 'grid':
        b = ch[1]; a = -(-m // b)
        rows = [net.orchain([X[t] for t in range(m) if t // b == i]) for i in range(a)]
        cols = [net.orchain([X[t] for t in range(m) if t % b == j]) for j in range(b)]
        z, u = emit(net, rows, f, policy); _, v = emit(net, cols, 0, policy)
        return z, net.gate('or', u, v)
    Q = ch[1]
    V = vertex_lists(m, Q)
    Ys = [[net.orchain([X[t] for t in L]) for L in P] for P in V]
    Z = []; W = []
    for Y in Ys:
        z, w = emit(net, Y, 1, policy); Z.append(z)
        if w is not None: W.append(w)
    r = len(Z)
    one = Z[0]; two = None; three = None
    if r >= 3 or f:
        for i in range(1, r):
            b = Z[i]; left = r - 1 - i            # wires still to come after b
            if two is not None:
                h = net.gate('and', two, b); three = h if three is None else net.gate('or', three, h)
            if left >= 1 and r >= 3:
                h = net.gate('and', one, b); two = h if two is None else net.gate('or', two, h)
            if left >= 2 or (f and (left >= 1 or r == 2)): one = net.gate('or', one, b)   # CHANGED: with f and r >= 3 the last part OR is left out
    outs = W + ([three] if three is not None else [])
    return (one if f else None), net.orchain(outs)

# ------------------------------------------------------------ exact checking
def evaluate(n, gates, x):
    w = list(x)
    for op, u, v in gates: w.append(w[u] & w[v] if op == 'and' else w[u] | w[v])
    return w

_TT = {}
def tables(n):
    """input columns and the two target columns as 2^n-bit integers (bit `mask` = value on input `mask`),
    computed by direct popcount of every mask"""
    if n not in _TT:
        cols = [0] * n; ge1 = 0; ge2 = 0
        for mask in range(1 << n):
            wt = bin(mask).count('1')
            if wt >= 1: ge1 |= 1 << mask
            if wt >= 2: ge2 |= 1 << mask
            for i in range(n):
                if (mask >> i) & 1: cols[i] |= 1 << mask
        _TT[n] = (cols, ge1, ge2)
    return _TT[n]

def check_block(n, f, policy, expect, slow=False):
    """build the block on inputs 0..n-1; check gate count == expect and, on ALL 2^n inputs, that the
    thr2 wire is [weight >= 2] and (f) the OR wire is [weight >= 1]. Gates are AND/OR of earlier wires only
    (asserted in Net.gate), so the circuit is monotone and constant-free by construction."""
    net = Net(n); z, w = emit(net, list(range(n)), f, policy)
    if len(net.gates) != expect: return False, 'count %d != %d' % (len(net.gates), expect)
    if not f and w != n + len(net.gates) - 1: return False, 'output is not the last gate'
    if slow:
        for mask in range(1 << n):
            x = [(mask >> i) & 1 for i in range(n)]; wt = sum(x)
            val = evaluate(n, net.gates, x)
            if val[w] != (wt >= 2): return False, 'thr2 wrong at %s' % x
            if f and val[z] != (wt >= 1): return False, 'or wrong at %s' % x
        return True, ''
    cols, ge1, ge2 = tables(n)
    val = list(cols)
    for op, u, v in net.gates: val.append(val[u] & val[v] if op == 'and' else val[u] | val[v])
    if val[w] != ge2: return False, 'thr2 wrong'
    if f and val[z] != ge1: return False, 'or wrong'
    return True, ''

# ------------------------------------------------------------ enumeration of size lists
def all_tight_lists(m):
    """EVERY list Q (order matters, entries >= 1, >= 2 parts) with m <= cap Q whose first m edges touch every
    vertex of Q.  Complete: the edges fill the blocks (0,1), (0,2), ... first, so once Q[0] * (sum of the other
    parts) >= m a further part would be untouched; and a touched part of size q needs q <= m.
    A list with untouched vertices has the same vertex lists as the tight list obtained by deleting them
    (an untouched vertex lies in an untouched trailing part, or in the last part of a partly filled first row,
    or in the two parts of a partly filled block (0,1); in each case shrinking keeps the placement)."""
    out = []
    def rec(Q):
        if len(Q) >= 2 and capacity(Q) >= m and sum(len(P) for P in vertex_lists(m, Q)) == sum(Q):
            out.append(tuple(Q))
        if len(Q) >= 2 and Q[0] * (sum(Q) - Q[0]) >= m: return
        for q in range(1, m + 1):
            rec(Q + [q])
    rec([])
    return out

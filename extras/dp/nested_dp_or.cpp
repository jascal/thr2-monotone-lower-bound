// VARIANT of nested_dp.cpp for the count NcO of Bound/T2NestedOr.lean: a multipartite block with at least three live parts
// delivers its OR for one gate instead of two (the only changed line is marked CHANGED).
// Exact optimum of the nested threshold-2 gate count NcO(ch, n, false) over ALL choice tables, and the exact
// minimum over Q of the paper's G(n, Q).  See README_DP.md for the recursion and the exactness argument.
// usage: nested_dp NMAX CMAX TABLEMAX out_prefix [slowgrid]
//   out_prefix.csv   : n,N0,N1,Gmin,kind0,flags      (N0 = min Nc(n,false), N1 = min Nc(n,true))
//   out_prefix.tab   : for m <= TABLEMAX one line per (m,f): "m f code args" (0 chain, 1 peel, 2 grid k, 3 multi Q)
//   out_prefix.gq    : for m <= TABLEMAX: "n Gmin Q..." a list attaining the minimum of G
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static const int INF = INT_MAX / 4;
static int isq(ll x){ ll r = (ll)sqrtl((long double)x); while (r*r > x) --r; while ((r+1)*(r+1) <= x) ++r; return (int)r; }

// used sizes of the live parts when m wires sit on the first m edges of the complete multipartite graph Q
// (blocks of part pairs (k,l), k<l, lexicographic; inside a block row-major) -- block arithmetic
static vector<int> usedSizes(ll m, const vector<int>& Q){
  int p = Q.size(); vector<ll> u(p, 0); ll rem = m;
  for (int k = 0; k < p && rem > 0; k++) for (int l = k+1; l < p && rem > 0; l++){
    ll h = min(rem, (ll)Q[k]*Q[l]); rem -= h;
    u[k] = max(u[k], (h + Q[l] - 1) / Q[l]); u[l] = max(u[l], min(h, (ll)Q[l]));
  }
  vector<int> out; if (rem > 0) return out;
  for (int k = 0; k < p; k++) if (u[k]) out.push_back((int)u[k]);
  return out;
}

struct Knap {            // multisets of part sizes: weight C = sum w(v), size S = sum v, P = sum v^2 (minimised)
  int CM; vector<int> D[3]; vector<unsigned short> par[3]; vector<int> w;     // layers: exactly 1, exactly 2, >= 3 parts
  vector<ll> best[3];                                                          // prefix max over C of max_S e2
  Knap(int cm): CM(cm) { for (int j = 0; j < 3; j++){ D[j].assign((size_t)(CM+1)*(CM+1), INF); par[j].assign((size_t)(CM+1)*(CM+1), 0); best[j].assign(CM+1, -1);} w.push_back(0); }
  inline size_t id(int C, int S) const { return (size_t)C*(CM+1) + S; }
  void add(int v, int wv){                 // items must be added in order v = 1, 2, ...
    w.push_back(wv);
    if (wv > CM || v > CM) return;
    if (wv < 1){ fprintf(stderr, "nonpositive weight %d at %d\n", wv, v); exit(2); }
    ll v2 = (ll)v*v;
    if (v2 < D[0][id(wv, v)]){ D[0][id(wv, v)] = (int)v2; par[0][id(wv, v)] = v; }
    for (int C = wv; C <= CM; C++) for (int S = v; S <= CM; S++){
      int a = D[0][id(C-wv, S-v)];
      if (a < INF && a + v2 < D[1][id(C, S)]){ D[1][id(C, S)] = a + v2; par[1][id(C, S)] = v; }
    }
    for (int C = wv; C <= CM; C++) for (int S = v; S <= CM; S++){
      int a = min(D[1][id(C-wv, S-v)], D[2][id(C-wv, S-v)]);
      if (a < INF && a + v2 < D[2][id(C, S)]){ D[2][id(C, S)] = a + v2; par[2][id(C, S)] = v; }
    }
    for (int j = 1; j < 3; j++){
      ll run = (wv > 0 ? best[j][wv-1] : -1);
      for (int C = wv; C <= CM; C++){
        ll mx = -1;
        for (int S = 0; S <= CM; S++){ int P = D[j][id(C, S)]; if (P < INF){ ll e = ((ll)S*S - P) / 2; if (e > mx) mx = e; } }
        if (mx > run) run = mx; best[j][C] = run;
      }
    }
  }
  int minC(int j, ll m) const {            // least C with a multiset of weight <= C (so of weight exactly some C' <= C) and e2 >= m
    if (best[j][CM] < m) return -1;
    int lo = 0, hi = CM; while (lo < hi){ int mid = (lo+hi)/2; if (best[j][mid] >= m) hi = mid; else lo = mid+1; }
    return lo;
  }
  // multisets of weight exactly C with e2 >= m (one per S), reconstructed
  vector<vector<int>> cands(int j, int C, ll m) const {
    vector<vector<int>> out;
    for (int S = 0; S <= CM; S++){
      int P = D[j][id(C, S)]; if (P >= INF || ((ll)S*S - P)/2 < m) continue;
      vector<int> ms; int c = C, s = S, lay = j;
      while (true){
        int v = par[lay][id(c, s)]; ms.push_back(v); c -= w[v]; s -= v;
        if (lay == 0) break;
        if (lay == 1) lay = 0; else lay = (D[1][id(c, s)] <= D[2][id(c, s)]) ? 1 : 2;
      }
      if (c != 0 || s != 0){ fprintf(stderr, "reconstruction failed\n"); exit(3); }
      ll S2 = 0, P2 = 0; for (int v : ms){ S2 += v; P2 += (ll)v*v; }
      if ((S2*S2 - P2)/2 >= m) out.push_back(ms);
    }
    return out;
  }
};
// an ordering of the multiset whose first m edges touch every vertex (checked by usedSizes); empty if none
static vector<int> tightOrder(ll m, vector<int> ms){
  sort(ms.begin(), ms.end());
  int p = ms.size();
  for (int i = 0; i < p; i++) for (int j = 0; j < p; j++){
    if (i == j) continue;
    if (i > 0 && ms[i] == ms[i-1]) continue;
    vector<int> Q; Q.push_back(ms[i]);
    for (int t = 0; t < p; t++) if (t != i && t != j) Q.push_back(ms[t]);
    Q.push_back(ms[j]);
    vector<int> u = usedSizes(m, Q);
    if (u == Q) return Q;
  }
  return {};
}
struct RMQ {             // append-only sparse table, range minimum
  vector<vector<int>> st; int n = 0;
  void push(int x){
    if (st.empty()) st.emplace_back();
    st[0].push_back(x); n++;
    for (int j = 1; (1 << j) <= n; j++){
      if ((int)st.size() <= j) st.emplace_back();
      int i = n - (1 << j);
      st[j].push_back(min(st[j-1][i], st[j-1][i + (1 << (j-1))]));   // st[j][i]
    }
  }
  int query(int l, int r) const { int j = 31 - __builtin_clz(r - l + 1); return min(st[j][l], st[j][r - (1 << j) + 1]); }
  int argq(int l, int r, int val) const { for (int i = l; i <= r; i++) if (st[0][i] == val) return i; return -1; }
};
int main(int argc, char** argv){
  int NMAX = atoi(argv[1]), CM = atoi(argv[2]), TM = atoi(argv[3]); string pre = argv[4]; bool slow = argc > 5;
  vector<int> N[2]; N[0].assign(NMAX+1, 0); N[1].assign(NMAX+1, 0);
  vector<int> Sc[2]; Sc[0].assign(NMAX+1, 0); Sc[1].assign(NMAX+1, 0);       // paper in-part cost scost(m, f)
  vector<int> Gm(NMAX+1, 0);
  Knap KN(CM), KG(CM);
  RMQ rq; rq.push(INF); rq.push(INF);                                       // index k: N0[k] - k  (k >= 2)
  FILE* fc = fopen((pre + ".csv").c_str(), "w"); FILE* ft = fopen((pre + ".tab").c_str(), "w"); FILE* fg = fopen((pre + ".gq").c_str(), "w");
  fprintf(fc, "n,N0,N1,Gmin,kind0,kind1,flags\n");
  ll nflag = 0;
  for (int m = 2; m <= NMAX; m++){
    // items m-1
    { int v = m-1; KN.add(v, N[1][v] - v + (v >= 2) + 5); KG.add(v, Sc[1][v] - v + (v >= 2) + 5); }
    // paper in-part cost
    for (int f = 0; f < 2; f++){
      if (m <= 8) Sc[f][m] = 3*m - 5 + f;
      else { int b = isq(m-1) + 1, a = (m + b - 1)/b; Sc[f][m] = (m-a) + (m-b) + Sc[f][a] + Sc[0][b] + 1; }
    }
    int flags = 0; int kinds[2];
    int c2 = KN.minC(1, m), c3 = KN.minC(2, m);
    if (c3 < 0 && m >= 12) flags |= 1;                                      // CMAX too small: result not certified
    vector<int> Q2, Q3;                                                     // tight ordered lists for the two multi options
    for (int f = 0; f < 2; f++){
      int best = 3*m - 5 + f, kind = 0, arg = 0;
      int pe = N[1][m-1] + 1 + (m-1 >= 2) + f; if (pe < best){ best = pe; kind = 1; }
      // grid
      if (m >= 3){
        if (!slow){
          int k = 2;
          while (k <= m-1){
            int a = (m + k - 1)/k; int kmax = (a >= 2) ? (m-1)/(a-1) : m-1; if (kmax > m-1) kmax = m-1;
            int mn = rq.query(k, kmax);
            int c = 2*m + 1 + (N[f][a] - a) + mn;
            if (c < best){ best = c; kind = 2; arg = rq.argq(k, kmax, mn); }
            k = kmax + 1;
          }
        } else {
          for (int k = 2; k <= m-1; k++){ int a = (m + k - 1)/k; int c = (m-a) + (m-k) + N[f][a] + N[0][k] + 1; if (c < best){ best = c; kind = 2; arg = k; } }
        }
      }
      if (c2 >= 0){ int c = 2*m + c2 - 11 + f; if (c < best){ best = c; kind = 3; } }
      if (c3 >= 0){ int c = 2*m + c3 - 13 + f; /* CHANGED: OR of all wires = OR of r-1 part indicators, one gate instead of two */ if (c < best){ best = c; kind = 4; } }
      N[f][m] = best; kinds[f] = kind;
      if (kind >= 3){
        vector<int>& Q = (kind == 3) ? Q2 : Q3;
        if (Q.empty()){
          for (auto& ms : KN.cands(kind == 3 ? 1 : 2, kind == 3 ? c2 : c3, m)){ Q = tightOrder(m, ms); if (!Q.empty()) break; }
          if (Q.empty()){ flags |= 2; nflag++; }                            // optimum of the relaxation not shown attained
        }
        if (m <= TM){ fprintf(ft, "%d %d 3", m, f); for (int q : Q) fprintf(ft, " %d", q); fprintf(ft, "\n"); }
      } else if (m <= TM){
        if (kind == 2) fprintf(ft, "%d %d 2 %d\n", m, f, arg); else fprintf(ft, "%d %d %d\n", m, f, kind);
      }
    }
    rq.push(N[0][m] - m);
    // minimum of G(m, Q): star Q = [m, 1], or a multiset of parts < m
    {
      int best = m - 1 + Sc[1][m]; int kind = 5; int g2 = KG.minC(1, m), g3 = KG.minC(2, m);
      if (g3 < 0 && m >= 12) flags |= 4;
      if (g2 >= 0 && 2*m + g2 - 11 < best){ best = 2*m + g2 - 11; kind = 3; }
      if (g3 >= 0 && 2*m + g3 - 13 < best){ best = 2*m + g3 - 13; kind = 4; }
      Gm[m] = best; vector<int> Q;
      if (kind >= 3){
        for (auto& ms : KG.cands(kind == 3 ? 1 : 2, kind == 3 ? g2 : g3, m)){ Q = tightOrder(m, ms); if (!Q.empty()) break; }
        if (Q.empty()){ flags |= 8; nflag++; }
      } else { Q = {m, 1}; }
      if (m <= TM){ fprintf(fg, "%d %d", m, best); for (int q : Q) fprintf(fg, " %d", q); fprintf(fg, "\n"); }
    }
    fprintf(fc, "%d,%d,%d,%d,%d,%d,%d\n", m, N[0][m], N[1][m], Gm[m], kinds[0], kinds[1], flags);
    if (m % 20000 == 0){ fprintf(stderr, "m=%d N0=%d G=%d flagged=%lld\n", m, N[0][m], Gm[m], nflag); fflush(fc); }
  }
  fclose(fc); fclose(ft); fclose(fg);
  fprintf(stderr, "done; flagged entries %lld\n", nflag);
  return 0;
}

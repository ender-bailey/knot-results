// Random walk through the diagrams of a knot M, looking for one to three crossing changes that undo it.
// Reads lines "changes seconds seed cap keep sealed axis pd..." and answers each with lines "H ..." and "N ...", then "E ...". See walk.py.
//
// A diagram is a list of joins: slot 4c+p is position p at crossing c, counterclockwise, with the under
// strand at 0 and 2, and o[s] is the slot at the other end of the edge at s.
//
// One crossing can be sealed (-1 for none). It stands for any tangle, so no move or change uses it, but whole strands
// may pass over or under it. The search then ends when the ends of the sealed spot are joined as in closure D of
// ball.py. So one find holds for every tangle. The tests by numbers are made with both signs of that crossing.
//
// One Goeritz matrix G gives the determinant and signature after any one or two changes in the same
// diagram, because a change only adds a matrix of rank one. So most changes are dropped without a move.
#include <algorithm>
#include <ctime>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

const int MAX = 64;
mt19937_64 rng;
int pick(int n) { return rng() % n; }

struct D {
  int n = 0, sealed = -1, axis = 0;
  short o[4 * MAX];

  void join(int a, int b) { o[a] = b; o[b] = a; }
  // Join what hangs on two slots that are about to go.
  void fuse(int a, int b) { join(o[a], o[b]); }

  void drop(int c) {
    int last = --n;
    if (c == last) return;
    if (last == sealed) sealed = c;
    int from[4];
    for (int p = 0; p < 4; p++) from[p] = o[4 * last + p];
    for (int p = 0; p < 4; p++) {
      int t = from[p];
      if (t / 4 == last) o[4 * c + p] = 4 * c + t % 4;
      else { o[4 * c + p] = t; o[t] = 4 * c + p; }
    }
  }
  void drop(int a, int b) { drop(max(a, b)); drop(min(a, b)); }

  void change(int c) {
    // Turn the crossing by one position, so that over becomes under.
    int from[4];
    for (int p = 0; p < 4; p++) from[p] = o[4 * c + p];
    for (int p = 0; p < 4; p++) {
      int t = from[p], s = 4 * c + (p + 1) % 4;
      if (t / 4 == c) t = 4 * c + (t % 4 + 1) % 4;
      o[s] = t;
      if (t / 4 != c) o[t] = s;
    }
  }
};

inline int at(int c, int p) { return 4 * c + (p & 3); }
inline int turn(int s, int k) { return (s & ~3) | ((s + k) & 3); }

// Arriving at slot s with a face on the right, the next edge of the face leaves at turn(s, 1).
int faces(const D &d, short *id) {
  int count = 0;
  fill(id, id + 4 * d.n, -1);
  for (int s = 0; s < 4 * d.n; s++) {
    if (id[s] >= 0) continue;
    for (int t = s; id[t] < 0; t = d.o[turn(t, 1)]) id[t] = count;
    count++;
  }
  return count;
}

bool small(D &d) {  // one first or second move that removes crossings
  for (int s = 0; s < 4 * d.n; s++) {
    int c = s / 4, t = d.o[s], e = t / 4;
    if (c == d.sealed || e == d.sealed) continue;
    if (t == turn(s, 1)) {
      if (d.n == 1) { d.n = 0; return true; }
      d.fuse(turn(s, 2), turn(s, 3));
      d.drop(c);
      return true;
    }
    if (e != c && (s & 1) == (t & 1) && d.o[turn(s, 1)] == turn(t, 3)) {
      if (d.n == 2) { d.n = 0; return true; }
      d.fuse(turn(s, 2), turn(t, 2));
      d.fuse(turn(s, 3), turn(t, 1));
      d.drop(c, e);
      return true;
    }
  }
  return false;
}

bool slide(D &d, int s1) {  // third move on the face that s1 arrives at
  int s2 = d.o[turn(s1, 1)], s3 = d.o[turn(s2, 1)];
  int s[3] = {s1, s2, s3};
  if (d.o[turn(s3, 1)] != s1 || s1 / 4 == s2 / 4 || s2 / 4 == s3 / 4 || s1 / 4 == s3 / 4) return false;
  if ((s1 & 1) == (s2 & 1) && (s2 & 1) == (s3 & 1)) return false;
  for (int i = 0; i < 3; i++)  // past the sealed spot the strand has to be over both others, or under both
    if (s[i] / 4 == d.sealed && (s[(i + 1) % 3] & 1) == (s[(i + 2) % 3] & 1)) return false;
  int old[6], now[6], out[6];
  for (int i = 0; i < 3; i++) {
    int next = s[(i + 1) % 3];
    old[2 * i] = turn(s[i], 3); now[2 * i] = next;
    old[2 * i + 1] = turn(next, 2); now[2 * i + 1] = turn(s[i], 1);
  }
  for (int i = 0; i < 6; i++) {
    out[i] = d.o[old[i]];
    for (int j = 0; j < 6; j++) if (out[i] == old[j]) { out[i] = now[j]; break; }
  }
  for (int i = 0; i < 6; i++) d.join(now[i], out[i]);
  for (int i = 0; i < 3; i++) d.join(turn(s[(i + 1) % 3], 2), turn(s[i], 3));
  return true;
}

void kink(D &d) {
  int s = pick(4 * d.n), t = d.o[s], c = d.n++, p = pick(4);
  d.join(at(c, p), at(c, p + 1));
  d.join(at(c, p + 2), s);
  d.join(at(c, p + 3), t);
}

bool push(D &d) {  // second move that adds two crossings
  int s = pick(4 * d.n), around[4 * MAX], count = 0;
  for (int t = d.o[turn(s, 1)]; t != s; t = d.o[turn(t, 1)]) around[count++] = t;
  if (!count) return false;
  int g = around[pick(count)], s0 = d.o[s], g0 = d.o[g];
  if (g == s0) return false;
  int a = d.n++, b = d.n++, k = pick(2);  // east is position k, north k + 1, west k + 2, south k + 3
  d.join(at(a, k + 2), s0); d.join(at(a, k), at(b, k)); d.join(at(b, k + 2), s);
  d.join(at(b, k + 1), g0); d.join(at(b, k + 3), at(a, k + 1)); d.join(at(a, k + 3), g);
  return true;
}

// Take the strand that enters at slot s over (or under) as many crossings as it goes, and lay it again
// along a shortest way. True if it changed the diagram. With slack 0 the diagram has to get smaller.
bool relay(D &d, int s, int slack, int longest = MAX) {
  int run[MAX], k = 0, level = s & 1, first = d.o[s], at_ = s;
  bool used[MAX] = {};
  while (k < longest && at_ / 4 != d.sealed && (at_ & 1) == level && !used[at_ / 4] && at_ / 4 != first / 4) {
    used[at_ / 4] = true;
    run[k++] = at_;
    at_ = d.o[turn(at_, 2)];
  }
  while (k && used[at_ / 4]) {  // the end may not be a crossing of the run
    used[run[k - 1] / 4] = false;
    at_ = run[--k];
  }
  if (k < 2 - slack) return false;  // a run over one crossing can only get shorter by a first move
  int last = at_;
  short id[4 * MAX], up[4 * MAX];
  int count = faces(d, id);
  iota(up, up + count, 0);
  auto find = [&](int x) { while (up[x] != x) x = up[x] = up[up[x]]; return x; };
  bool gone[4 * MAX] = {};
  for (int i = 0; i <= k; i++) {
    int t = i < k ? run[i] : last;
    up[find(id[t])] = find(id[d.o[t]]);
    gone[t] = gone[d.o[t]] = true;
  }
  int from = find(id[first]), to = find(id[last]);
  short before[4 * MAX], dist[4 * MAX];
  fill(dist, dist + count, -1);
  vector<int> queue = {from};
  dist[from] = 0;
  static thread_local vector<vector<int>> sides;
  if ((int)sides.size() < count) sides.resize(count);
  for (int f = 0; f < count; f++) sides[f].clear();
  int turned = pick(4 * d.n);
  for (int q = 0; q < 4 * d.n; q++) {
    int t = (q + turned) % (4 * d.n);
    if (!gone[t]) sides[find(id[t])].push_back(t);
  }
  for (size_t q = 0; q < queue.size() && dist[to] < 0; q++) {
    int f = queue[q];
    if (dist[f] >= k - 1 + slack) break;
    for (int t : sides[f]) {
      int g = find(id[d.o[t]]);
      if (dist[g] < 0) { dist[g] = dist[f] + 1; before[g] = t; queue.push_back(g); }
    }
  }
  if (dist[to] < 0 || dist[to] > k - 1 + slack || d.n - k + dist[to] >= MAX) return false;
  vector<int> way;
  for (int f = to; f != from; f = find(id[before[f]])) way.push_back(before[f]);
  reverse(way.begin(), way.end());
  for (int &t : way) while (used[t / 4]) t = d.o[turn(t, 2)];  // edges join where the run is taken away
  D x = d;
  for (int i = 0; i < k; i++) x.fuse(turn(run[i], 1), turn(run[i], 3));
  int loose = first;
  for (int t : way) {
    int c = x.n++, other = x.o[t];
    // The edge runs north to t, and we come from the east.
    int north = level ? 0 : 1;
    x.join(at(c, north), t); x.join(at(c, north + 2), other);
    x.join(at(c, north + 3), loose);
    loose = at(c, north + 1);
  }
  x.join(loose, last);
  vector<int> dead;
  for (int i = 0; i < k; i++) dead.push_back(run[i] / 4);
  sort(dead.rbegin(), dead.rend());
  for (int c : dead) x.drop(c);
  d = x;
  return true;
}

void reduce(D &d) {
  for (bool more = true; more && d.n;) {
    more = false;
    while (d.n && small(d)) {}
    if (!d.n) return;
    int start = pick(4 * d.n);
    for (int q = 0; q < 4 * d.n && !more; q++) {
      int s = (q + start) % (4 * d.n);  // only where a run over two or more crossings starts
      bool starts = ((d.o[s] ^ s) & 1) || d.o[s] / 4 == d.sealed;
      if (starts && !((d.o[turn(s, 2)] ^ s) & 1)) more = relay(d, s, 0);
    }
  }
}

void settle(D &d, int rounds) {
  reduce(d);
  for (int q = 0; q < rounds && d.n; q++) {
    int size = d.n;
    if (pick(2)) relay(d, pick(4 * d.n), 1, 1 + pick(4));
    else for (int t = 0; t < 12 && !slide(d, pick(4 * d.n)); t++) {}
    reduce(d);
    if (d.n < size) q = -1;
  }
}

void stir(D &d, int steps, int cap) {
  for (int q = 0; q < steps; q++) {
    int kind = pick(20);
    if (kind < 1) { if (d.n < cap) kink(d); }
    else if (kind < 5) { if (d.n + 1 < cap) push(d); }
    else if (kind < 8) relay(d, pick(4 * d.n), d.n < cap ? 1 + pick(3) : 1, 1 + pick(4));
    else for (int t = 0; t < 12 && !slide(d, pick(4 * d.n)); t++) {}
  }
}

struct Way { int in[MAX][2]; short edge[4 * MAX]; };  // where the strands enter, and labels along the knot

void walk_along(const D &d, Way &w) {
  int s = 0;
  for (int e = 1; e <= 2 * d.n; e++) {
    w.in[s / 4][s & 1] = s & 3;
    w.edge[s] = w.edge[d.o[s]] = e;
    s = d.o[turn(s, 2)];
  }
}

// Nothing left, or only the sealed spot with its ends joined on the left and on the right.
bool done(const D &d) {
  return !d.n || (d.n == 1 && d.sealed == 0 && d.o[d.axis & 3] == ((d.axis + 3) & 3));
}

string pd(const D &d) {
  if (!d.n) return "0";
  Way w;
  walk_along(d, w);
  string out = to_string(d.n);
  for (int c = 0; c < d.n; c++) for (int p = 0; p < 4; p++) out += " " + to_string(w.edge[at(c, w.in[c][0] + p)]);
  if (d.sealed >= 0) out += " s " + to_string(d.sealed) + " " + to_string((d.axis - w.in[d.sealed][0]) & 1);
  return out;
}

struct Goeritz {
  int m;
  double det, V[MAX][MAX], inv[MAX][MAX], Q[MAX][MAX];
  int eta[MAX], term[MAX], signature;

  // The same choices as in goeritz.py.
  bool fill(const D &d) {
    short id[4 * MAX];
    int count = faces(d, id), colour[4 * MAX];
    fill_n(colour, count, -1);
    vector<int> stack = {id[0]};
    vector<vector<int>> corners(count);
    for (int s = 0; s < 4 * d.n; s++) corners[id[s]].push_back(s);
    colour[id[0]] = 0;
    int size[2] = {1, 0};
    while (!stack.empty()) {
      int f = stack.back(); stack.pop_back();
      for (int s : corners[f]) for (int q = 0; q < 4; q++) {
        int g = id[at(s / 4, q)];
        if (colour[g] < 0) { colour[g] = (colour[f] + s + q) & 1; size[colour[g]]++; stack.push_back(g); }
      }
    }
    int white = size[1] < size[0], index[4 * MAX], next = -1;
    for (int f = 0; f < count; f++) if (colour[f] == white) index[f] = next++;
    m = next;
    Way w;
    walk_along(d, w);
    double A[MAX][2 * MAX] = {};
    for (int c = 0; c < d.n; c++) {
      int start = colour[id[4 * c]] == white ? 0 : 1;
      eta[c] = start ? -1 : 1;
      term[c] = (((w.in[c][1] - w.in[c][0]) & 3) == 1) != (eta[c] == 1);
      std::fill(V[c], V[c] + m, 0.);
      int a = index[id[at(c, start)]], b = index[id[at(c, start + 2)]];
      if (a >= 0) V[c][a] += 1;
      if (b >= 0) V[c][b] -= 1;
      for (int i : {a, b}) for (int j : {a, b}) if (i >= 0 && j >= 0 && a != b) A[i][j] += eta[c] * (i == j ? 1 : -1);
    }
    double B[MAX][MAX];
    for (int i = 0; i < m; i++) { copy(A[i], A[i] + m, B[i]); A[i][m + i] = 1; }
    det = 1;
    for (int i = 0; i < m; i++) {
      int best = i;
      for (int r = i + 1; r < m; r++) if (fabs(A[r][i]) > fabs(A[best][i])) best = r;
      if (fabs(A[best][i]) < 1e-9) return false;
      if (best != i) { swap_ranges(A[i], A[i] + 2 * m, A[best]); det = -det; }
      det *= A[i][i];
      double f = 1 / A[i][i];
      for (int j = i; j < 2 * m; j++) A[i][j] *= f;
      for (int r = 0; r < m; r++) if (r != i && A[r][i]) {
        double g = A[r][i];
        for (int j = i; j < 2 * m; j++) A[r][j] -= g * A[i][j];
      }
    }
    if (fabs(det) > 1e9) return false;
    det = round(det);
    for (int i = 0; i < m; i++) copy(A[i] + m, A[i] + 2 * m, inv[i]);
    signature = sign(B);
    for (int c = 0; c < d.n; c++) signature -= eta[c] * term[c];
    for (int c = 0; c < d.n; c++) {
      double y[MAX];
      for (int i = 0; i < m; i++) { y[i] = 0; for (int j = 0; j < m; j++) y[i] += inv[i][j] * V[c][j]; }
      for (int e = 0; e <= c; e++) { double q = 0; for (int i = 0; i < m; i++) q += V[e][i] * y[i]; Q[c][e] = Q[e][c] = q; }
    }
    return true;
  }

  // Signature of a symmetric matrix, by symmetric elimination with 1x1 and 2x2 pivots.
  int sign(double B[MAX][MAX]) {
    vector<int> left(m);
    iota(left.begin(), left.end(), 0);
    int total = 0;
    while (!left.empty()) {
      int best = left[0], a = -1, b = -1;
      double off = 0;
      for (int i : left) {
        if (fabs(B[i][i]) > fabs(B[best][best])) best = i;
        for (int j : left) if (i < j && fabs(B[i][j]) > off) { off = fabs(B[i][j]); a = i; b = j; }
      }
      if (fabs(B[best][best]) >= 0.5 * off) {
        double p = B[best][best];
        total += p > 0 ? 1 : -1;
        left.erase(std::find(left.begin(), left.end(), best));
        for (int i : left) for (int j : left) B[i][j] -= B[i][best] * B[best][j] / p;
      } else {  // both diagonal entries are small next to B[a][b], so this pivot has signature 0
        double x = B[a][a], y = B[a][b], z = B[b][b], e = x * z - y * y;
        left.erase(std::find(left.begin(), left.end(), a));
        left.erase(std::find(left.begin(), left.end(), b));
        for (int i : left) for (int j : left)
          B[i][j] -= (B[i][a] * (z * B[a][j] - y * B[b][j]) + B[i][b] * (x * B[b][j] - y * B[a][j])) / e;
      }
    }
    return total;
  }

  double factor(int i) const { return 1 - 2 * eta[i] * Q[i][i]; }
  int after(int i) const { return signature + 2 * eta[i] * term[i] - (factor(i) < 0 ? 2 * eta[i] : 0); }

  // Determinant and signature after changing i and j.
  pair<int, int> both(int i, int j) const {
    double f = factor(i), two = f * factor(j) - 4 * eta[i] * eta[j] * Q[i][j] * Q[i][j];
    int s = after(i) + 2 * eta[j] * term[j];
    if (f != 0 && two / f < 0) s -= 2 * eta[j];
    return {(int)llround(two * det), s};
  }

  // Lickorish: could the knot after changing i have u <= 1, going by its linking form?
  bool linking(int i) const {
    long long d = llround(fabs(det * factor(i)));
    if (d == 1) return true;
    if (d > 200000) return true;
    double f = factor(i), y[MAX];
    for (int a = 0; a < m; a++) { y[a] = 0; for (int b = 0; b < m; b++) y[a] += inv[a][b] * V[i][b]; }
    long long common = d, value = -1;
    for (int a = 0; a < m; a++) {
      long long row = d, diagonal = 0;
      for (int b = 0; b < m; b++) {
        long long x = llround((inv[a][b] + 2 * eta[i] * y[a] * y[b] / f) * d);
        row = __gcd(row, llabs(x));
        if (a == b) diagonal = x;
      }
      common = __gcd(common, row);
      if (row == 1 && value < 0) value = ((diagonal % d) + d) % d;
    }
    if (common > 1) return false;
    if (value < 0) return true;
    static unordered_map<long long, vector<bool>> known;  // values a with a s^2 = +-2 mod d
    vector<bool> &good = known[d];
    if (good.empty()) {
      good.assign(d, false);
      vector<bool> square(d);
      for (long long k = 0; k < d; k++) square[k * k % d] = true;
      for (long long a = 0; a < d; a++) if (__gcd(a, d) == 1) {
        // a s^2 = +-2 has a solution exactly when +-2a is a square times a unit square
        good[a] = square[2 * a % d] || square[(2 * d - 2 * a) % d];
      }
    }
    return good[value];
  }
};

// Alexander polynomial at a point t of small order, raised to that order, so units don't matter.
const uint64_t P = 2305843009213693921ULL;  // prime, 1 mod 32
uint64_t mul(uint64_t a, uint64_t b) { return (__uint128_t)a * b % P; }
uint64_t power(uint64_t a, uint64_t e) { uint64_t r = 1; for (; e; e >>= 1, a = mul(a, a)) if (e & 1) r = mul(r, a); return r; }

uint64_t alexander(const D &d, uint64_t t) {
  int n = d.n, arc[4 * MAX], count = 0;
  Way w;
  walk_along(d, w);
  int s = at(0, w.in[0][0] + 2);  // leave an undercrossing, one arc per undercrossing
  for (int q = 0; q < 2 * n; q++) {
    int e = d.o[s];
    arc[s] = arc[e] = count;
    if (!(e & 1)) count++;
    s = turn(e, 2);
  }
  static thread_local uint64_t A[MAX][MAX];
  for (int c = 0; c < n; c++) {
    fill(A[c], A[c] + n, 0);
    bool b = ((w.in[c][1] - w.in[c][0]) & 3) == 1;
    int in = arc[at(c, w.in[c][0])], out = arc[at(c, w.in[c][0] + 2)], over = arc[at(c, 1)];
    if (!b) swap(in, out);
    auto add = [&](int j, uint64_t x) { A[c][j] = (A[c][j] + x) % P; };
    add(over, (1 + P - t) % P); add(in, t); add(out, P - 1);
  }
  uint64_t det = 1;
  for (int i = 0; i < n - 1; i++) {
    int r = i;
    while (r < n - 1 && !A[r][i]) r++;
    if (r == n - 1) return 0;
    if (r != i) swap_ranges(A[r], A[r] + n, A[i]);
    det = mul(det, A[i][i]);
    uint64_t inverse = power(A[i][i], P - 2);
    for (int k = i + 1; k < n - 1; k++) if (A[k][i]) {
      uint64_t f = P - mul(A[k][i], inverse);
      for (int j = i; j < n - 1; j++) A[k][j] = (A[k][j] + mul(f, A[i][j])) % P;
    }
  }
  return power(det, 32);
}

struct Key {
  int det, sig; uint64_t a;
  bool operator<(const Key &k) const { return tie(det, sig, a) < tie(k.det, k.sig, k.a); }
};

bool unknots(D d, int c) {
  d.change(c);
  settle(d, 12);
  return done(d);
}

// The numbers for a diagram, with both signs of the sealed crossing if there is one.
struct Numbers {
  Goeritz g[2];
  int count;
  bool fill(const D &d) {
    count = d.sealed < 0 ? 1 : 2;
    if (!g[0].fill(d)) return false;
    if (count == 1) return true;
    D y = d;
    y.change(d.sealed);
    return g[1].fill(y);
  }
  int det(int i) const { return abs((int)llround(g[0].det * g[0].factor(i))); }
  int sig(int i) const { int s = abs(g[0].after(i)); return count == 1 ? s : max(s, abs(g[1].after(i))); }
  // With a sealed spot that holds n twists the determinant is |a n + b|. One more change can leave the closed spot for every n only
  // if a is twice a square (docs/step-law.md). The two signs of the spot give a as half their sum or half their difference.
  bool square(int i) const {
    long p = llround(g[0].det * g[0].factor(i)), q = llround(g[1].det * g[1].factor(i));
    for (long a : {labs(p + q), labs(p - q)}) {  // a is now twice as large, so it must be a square
      long r = lround(sqrt((double)a));
      if (a % 4 == 0 && r * r == a) return true;
    }
    return false;
  }
  bool linking(int i) const { return g[0].linking(i) && (count == 1 || (g[1].linking(i) && square(i))); }
  bool unknot(int i) const {
    for (int k = 0; k < count; k++) if (llround(fabs(g[k].det * g[k].factor(i))) != 1 || g[k].after(i)) return false;
    return true;
  }
  bool unknot(int i, int j) const {
    for (int k = 0; k < count; k++) { auto [e, s] = g[k].both(i, j); if (abs(e) != 1 || s) return false; }
    return true;
  }
  int signature() const { return count == 1 ? abs(g[0].signature) : max(abs(g[0].signature), abs(g[1].signature)); }
};

struct Step { D d; int c; };  // a diagram and the crossing changed in it

// Can two changes undo the knot of d? Looks at d itself, then at each N it leads to.
// `tries` diagrams of each N are tested. `note` hears of every N, and says whether to look at it.
template <class Note> bool two(const D &d, int tries, vector<Step> &out, Note note) {
  Numbers g, h;
  if (d.n < 3 || !g.fill(d) || g.signature() > 4) return false;
  for (int i = 0; i < d.n; i++) {
    if (i == d.sealed || g.sig(i) > 2 || !g.linking(i)) continue;
    D y = d;
    y.change(i);
    for (int j = 0; j < d.n; j++) {
      if (i == j || j == d.sealed || !g.unknot(i, j)) continue;
      if (unknots(y, j)) { out = {{d, i}, {y, j}}; return true; }
    }
    settle(y, 3);
    if (done(y)) { out = {{d, i}}; return true; }
    if (!note(d, i, y, g.det(i), g.sig(i))) continue;
    int size = y.n;
    for (int q = 0; q < tries; q++) {
      if (q) { stir(y, 6, size + 6); while (y.n && small(y)) {} }
      if (y.n < 3 || !h.fill(y)) continue;
      for (int j = 0; j < y.n; j++) {
        if (j == y.sealed || !h.unknot(j)) continue;
        if (unknots(y, j)) { out = {{d, i}, {y, j}}; return true; }
      }
    }
  }
  return false;
}

int main() {
  string line;
  uint64_t point = 0;
  for (uint64_t g = 2; !point; g++) {  // a point of order 32
    uint64_t t = power(g, (P - 1) / 32);
    if (power(t, 16) != 1) point = t;
  }
  while (getline(cin, line)) {
    istringstream in(line);
    double seconds;
    int changes, seed, cap, keep, x;
    D start;
    in >> changes >> seconds >> seed >> cap >> keep >> start.sealed >> start.axis;
    vector<int> code;
    while (in >> x) code.push_back(x);
    rng.seed(seed);
    start.n = code.size() / 4;
    cap = min(MAX - 4, max(cap, start.n));
    map<int, int> open;
    for (int s = 0; s < (int)code.size(); s++) {
      if (open.count(code[s])) start.join(s, open[code[s]]);
      else open[code[s]] = s;
    }
    clock_t begin = clock();  // processor time, so that a busy machine does not make the search weaker
    auto spent = [&] { return double(clock() - begin) / CLOCKS_PER_SEC; };
    long diagrams = 0, tested = 0;
    map<Key, int> seen;
    vector<Step> steps;
    bool hit = false;
    D d = start;
    // Look around each knot a few times, more often while it is new.
    auto fresh = [&](const D &y, int det, int sig, int often) {
      int &times = seen[{det, sig, alexander(y, point)}];
      if (times++ > often && pick(times) > often) return 0;
      tested++;
      return times;
    };
    auto note = [&](const D &big, int i, const D &y, int det, int sig) {
      int times = fresh(y, det, sig, 40);
      if (changes == 2 && times && times <= keep) printf("N %s | %d | %s\n", pd(big).c_str(), i, pd(y).c_str());
      return times > 0;
    };
    while (!hit && spent() < seconds) {
      if (d.n < 3 || pick(200) == 0) d = start;
      stir(d, 4 + pick(12), cap);
      while (d.n && small(d)) {}
      if (pick(6) == 0 || d.n >= cap) settle(d, 2);
      if (done(d)) break;
      if (d.n < 3) continue;
      diagrams++;
      if (changes == 2) { hit = two(d, 4, steps, note); continue; }
      static Numbers g;
      if (!g.fill(d)) continue;
      if (changes == 1) {
        for (int i = 0; i < d.n && !hit; i++) {
          if (i == d.sealed || !g.unknot(i)) continue;
          if (unknots(d, i)) { steps = {{d, i}}; hit = true; }
        }
        continue;
      }
      // Three changes: make one, then look for two in a few diagrams of the result.
      vector<int> order(d.n);
      iota(order.begin(), order.end(), 0);
      shuffle(order.begin(), order.end(), rng);
      for (int q = 0; q < min(d.n, 6) && !hit && spent() < seconds; q++) {
        int i = order[q], sig = g.sig(i);
        if (i == d.sealed || sig > 4) continue;
        D y = d;
        y.change(i);
        settle(y, 3);
        if (done(y)) { steps = {{d, i}}; hit = true; break; }
        if (y.n < 3 || !fresh(y, g.det(i), sig + 100, 10)) continue;
        int size = y.n;
        auto any = [&](const D &, int, const D &z, int det, int s) { return fresh(z, det, s, 40) > 0; };
        for (int r = 0; r < 8 && !hit && y.n >= 3; r++) {
          vector<Step> rest;
          if (two(y, 2, rest, any)) {
            steps = {{d, i}};
            steps.insert(steps.end(), rest.begin(), rest.end());
            hit = true;
          }
          stir(y, 6, size + 8);
          while (y.n && small(y)) {}
        }
      }
    }
    if (hit) {
      printf("H");
      for (auto &s : steps) printf(" | %s | %d", pd(s.d).c_str(), s.c);
      puts("");
    }
    printf("E %ld %ld %zu %.2f\n", diagrams, tested, seen.size(), spent());
    fflush(stdout);
  }
}

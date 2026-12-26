// Join two knot diagrams by Reidemeister moves, using random walks from both ends.
// usage: movewalk A B seconds seed. Arguments and output are those of movepath.
// Each walk starts from one of the smallest diagrams found so far, pushes up to two
// strands over their neighbours, slides triangles, then removes what it can. This
// finds long paths through larger diagrams that movepath's exhaustive search misses.
#define MOVEWALK
#include "movepath.cpp"

typedef vector<pair<Mv, D>> Path;
struct Node { D d; int parent; Path path; };

int pick(int n) { return rng() % n; }

Mv kink(int s) {
  Mv m; m.k = 1; m.a[0] = s / 4; m.a[1] = s % 4;
  return m;
}

// The two-sided or triangular face that may start at slot s.
Mv face(const Adj &a, int s, int sides) {
  Mv m; m.k = sides;
  for (int i = 0; i < sides; i++) {
    m.a[2 * i] = s / 4; m.a[2 * i + 1] = s % 4;
    s = a.o[s / 4 * 4 + (s + 1) % 4];
  }
  return m;
}

bool take(D &d, const Mv &m, Path &path) {
  D next;
  if (!apply(d, m, next)) return false;
  path.push_back({m, next});
  d = next;
  return true;
}

bool reduce(D &d, Path &path) {
  int n = 4 * d.size();
  if (!n) return false;
  Adj a(d);
  for (int q = 0, s = pick(n); q < n; q++, s = (s + 1) % n)
    if (take(d, kink(s), path) || take(d, face(a, s, 2), path)) return true;
  return false;
}

bool slide(D &d, Path &path) {
  int n = 4 * d.size();
  if (n < 12) return false;
  Adj a(d);
  for (int q = 0, s = pick(n); q < n; q++, s = (s + 1) % n)
    if (take(d, face(a, s, 3), path)) return true;
  return false;
}

// Push one edge of a random face over or under another edge of it.
void push(D &d, Path &path) {
  int n = d.size(), top = 0;
  Adj a(d);
  vector<int> id, unused;
  faces(a, id);
  for (auto &c : d) for (int x : c) top = max(top, x);
  for (int tries = 0; tries < 50; tries++) {
    int e = pick(4 * n), g = pick(4 * n), over = pick(2);
    int le = d[e / 4][e % 4], lg = d[g / 4][g % 4];
    if (e == g || id[e] != id[g] || le == lg) continue;
    D x = d;
    int hs = a.o[g];
    x[e / 4][e % 4] = top + 3;
    x[hs / 4][hs % 4] = top + 4;
    array<int, 4> c = {top + 1, top + 2, le, lg}, b = {top + 2, top + 1, top + 4, top + 3}, C, B;
    for (int s = 0; s < 4; s++) { C[(over + s) % 4] = c[s]; B[(1 - over + s) % 4] = b[s]; }
    x.push_back(C); x.push_back(B);
    if (faces(Adj(x), unused) != n + 4) continue;
    Mv m; m.up = 1; m.k = 2;
    m.a[0] = n; m.a[1] = over; m.a[2] = n + 1; m.a[3] = 1 - over;
    D back;
    if (!apply(x, m, back) || back != d) continue;
    path.push_back({m, x});
    d = x;
    return;
  }
}

void print(const vector<Node> &nodes, int id) {
  vector<int> ids;
  for (; id >= 0; id = nodes[id].parent) ids.push_back(id);
  Path all = {{Mv(), nodes[ids.back()].d}};
  for (auto it = ids.rbegin(); it != ids.rend(); it++)
    all.insert(all.end(), nodes[*it].path.begin(), nodes[*it].path.end());
  map<D, size_t> last;  // skip loops that return to the same labelled diagram
  for (size_t i = 0; i < all.size(); i++) last[all[i].second] = i;
  printf("[");
  Mv m;
  for (size_t i = 0; i < all.size();) {
    const int *a = m.a;
    printf("%s{\"up\":%d,\"k\":%d,\"a\":[%d,%d,%d,%d,%d,%d],\"d\":", i ? "," : "", m.up, m.k,
           a[0], a[1], a[2], a[3], a[4], a[5]);
    pd(all[i].second);
    printf("}");
    i = last[all[i].second] + 1;
    if (i < all.size()) m = all[i].first;
  }
  printf("]");
}

#ifndef CHANGEWALK
int main(int, char **v) {
  const int slack = 3;  // how far above the smallest diagram to keep going
  bool two = v[2][0] != '-';
  double limit = atof(v[3]);
  rng.seed(atoi(v[4]));
  vector<Node> nodes;
  unordered_map<string, int> seen[2];
  vector<vector<int>> sized[2];
  size_t least[2] = {99, 99};
  int meet[2] = {-1, -1};
  auto add = [&](const D &d, int parent, const Path &path, int side) {
    string key = canon(d);
    int id = nodes.size();
    if (!seen[side].emplace(key, id).second) return;
    nodes.push_back({d, parent, path});
    if (sized[side].size() <= d.size()) sized[side].resize(d.size() + 1);
    sized[side][d.size()].push_back(id);
    least[side] = min(least[side], d.size());
    if (!two) { if (d.empty()) meet[0] = id; return; }
    auto other = seen[1 - side].find(key);
    if (other != seen[1 - side].end()) { meet[side] = id; meet[1 - side] = other->second; }
  };
  add(rd(v[1]), -1, {}, 0);
  if (two) add(rd(v[2]), -1, {}, 1);
  auto start = chrono::steady_clock::now();
  for (long it = 0; meet[0] < 0; it++) {
    if (chrono::duration<double>(chrono::steady_clock::now() - start).count() > limit) break;
    int side = two ? it & 1 : 0;
    size_t n = least[side];
    while (pick(3) == 0 && n < least[side] + slack) n++;
    if (n >= sized[side].size() || sized[side][n].empty()) n = least[side];
    int from = sized[side][n][pick(sized[side][n].size())];
    D d = nodes[from].d;
    Path path;
    for (int i = pick(3); i--;) {
      push(d, path);
      for (int j = pick(4); j--;) slide(d, path);
    }
    for (int j = pick(20); j--;) slide(d, path);
    for (int q = 0; q < 30; q++) {
      while (reduce(d, path));
      if (!slide(d, path)) break;
    }
    while (reduce(d, path));
    if (d.size() <= least[side] + slack) add(d, from, path, side);
  }
  if (meet[0] < 0) { printf("null\n"); return 1; }
  printf("{\"f\":");
  print(nodes, meet[0]);
  printf(",\"b\":");
  if (two) print(nodes, meet[1]); else printf("null");
  printf("}\n");
}
#endif

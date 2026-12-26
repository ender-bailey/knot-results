// Join two families of diagrams by moves that work for every member at once.
// usage: boxwalk path A B axis seconds seed [sealed]
//        boxwalk change A B axis seconds seed [sealed]
// A and B are PD codes as flat lists of numbers. The first crossing of each is a box: it
// stands for a row of crossings from its left ends to its right ends, which are slots
// axis, axis + 3 and axis + 1, axis + 2. "path" finds moves from A to B, or to the
// round unknot if B is "-". "change" finds a small diagram of A's family in which one
// crossing change leads to B's.
//
// Allowed: any move that leaves the box alone, a strand passing over or under the whole box from
// left to right or back (a triangle at a left or right corner of the box), and undoing the box
// when its two left or two right ends are joined (a kink there), and moving a crossing that
// continues the row from one end of the box to the other. With "sealed" only the first and the third
// kind: nothing passes the box, as lean/tools/family.py needs.
#define MOVEWALK
#include "../../lean/tools/movepath.cpp"

int axis_;
bool sealed_ = false;
struct Box { D d; bool box = true; };
struct Step { Mv m; Box b; };
typedef vector<Step> Path;
int pick(int n) { return rng() % n; }

string key(const Box &x) {
  if (!x.box) return "-" + canon(x.d);
  const D &d = x.d;
  int n = d.size();
  Adj a(d);
  string best;
  vector<int> num(n), r(n), q;
  for (int t = 0; t < 4; t += 2) {
    fill(num.begin(), num.end(), -1);
    q = {0}; num[0] = 0; r[0] = t;
    string z;
    for (int h = 0; h < (int)q.size(); h++) {
      int c = q[h];
      for (int p = 0; p < 4; p++) {
        int y = a.o[4 * c + (r[c] + p) % 4], e = y / 4, pt = y % 4;
        if (num[e] < 0) { num[e] = q.size(); r[e] = pt & 2; q.push_back(e); }
        z.push_back(char(num[e] * 4 + ((pt - r[e] + 4) & 3)));
      }
    }
    if (best.empty() || z < best) best = z;
  }
  return best;
}

bool allowed(const Box &x, const Mv &m) {
  if (!x.box) return true;
  int hit = -1;
  for (int i = 0; i < m.k; i++) if (m.a[2 * i] == 0) hit = i;
  if (hit < 0) return true;
  if (m.k == 2 || m.up) return false;
  if ((m.a[2 * hit + 1] - axis_ - 1) % 2) return false;
  if (m.k == 1) return true;
  if (sealed_) return false;
  return (m.a[2 * ((hit + 1) % 3) + 1] + m.a[2 * ((hit + 2) % 3) + 1]) % 2;
}

bool take(Box &x, const Mv &m, Path &path) {
  Box next;
  if (!allowed(x, m) || !apply(x.d, m, next.d)) return false;
  next.box = x.box && !(m.k == 1 && m.a[0] == 0);
  path.push_back({m, next});
  x = next;
  return true;
}

Mv face(const Adj &a, int s, int sides) {
  Mv m; m.k = sides;
  for (int i = 0; i < sides; i++) {
    m.a[2 * i] = s / 4; m.a[2 * i + 1] = s % 4;
    s = a.o[s / 4 * 4 + (s + 1) % 4];
  }
  return m;
}

// Move the crossing next to the left (side 1) or right (side 0) of the box to the other side.
bool swap_ends(Box &x, int side, Path &path) {
  if (sealed_ || !x.box || x.d.size() < 2) return false;
  Adj a(x.d);
  // slots of the box: at the end where the crossing is, and across from them
  int p = (axis_ + (side ? 3 : 1)) % 4, q = (p + 1) % 4;
  int s = a.o[p], t = a.o[q], c = s / 4;
  if (c == 0 || t / 4 != c || s % 4 != (t % 4 + 1) % 4) return false;
  Box next = x;
  auto &b = next.d[0], &e = next.d[c];
  int s1 = s % 4, t1 = t % 4;
  auto old = x.d[0], was = x.d[c];
  // the crossing's far ends become the box's, and it goes between the box and the other ends
  b[p] = was[(s1 + 1) % 4];
  b[q] = was[(t1 + 3) % 4];
  b[(q + 1) % 4] = old[q];
  b[(p + 3) % 4] = old[p];
  e[(t1 + 3) % 4] = old[q];
  e[(s1 + 1) % 4] = old[p];
  e[t1] = old[(q + 1) % 4];
  e[s1] = old[(p + 3) % 4];
  vector<int> id;
  if (faces(Adj(next.d), id) != (int)next.d.size() + 2) return false;
  Mv m; m.k = 4; m.a[0] = c; m.a[1] = side;
  path.push_back({m, next});
  x = next;
  return true;
}

bool reduce(Box &x, Path &path) {
  int n = 4 * x.d.size();
  if (!n) return false;
  Adj a(x.d);
  for (int q = 0, s = pick(n); q < n; q++, s = (s + 1) % n)
    if (take(x, face(a, s, 1), path) || take(x, face(a, s, 2), path)) return true;
  return false;
}

bool slide(Box &x, Path &path) {
  int n = 4 * x.d.size();
  if (n < 12) return false;
  Adj a(x.d);
  for (int q = 0, s = pick(n); q < n; q++, s = (s + 1) % n)
    if (take(x, face(a, s, 3), path)) return true;
  return false;
}

void push(Box &x, Path &path) {
  D &d = x.d;
  int n = d.size(), top = 0;
  if (!n) return;
  Adj a(d);
  vector<int> id, unused;
  faces(a, id);
  for (auto &c : d) for (int y : c) top = max(top, y);
  for (int tries = 0; tries < 50; tries++) {
    int e = pick(4 * n), g = pick(4 * n), over = pick(2);
    int le = d[e / 4][e % 4], lg = d[g / 4][g % 4];
    if (e == g || id[e] != id[g] || le == lg) continue;
    D y = d;
    int hs = a.o[g];
    y[e / 4][e % 4] = top + 3;
    y[hs / 4][hs % 4] = top + 4;
    array<int, 4> c = {top + 1, top + 2, le, lg}, b = {top + 2, top + 1, top + 4, top + 3}, C, B;
    for (int s = 0; s < 4; s++) { C[(over + s) % 4] = c[s]; B[(1 - over + s) % 4] = b[s]; }
    y.push_back(C); y.push_back(B);
    if (faces(Adj(y), unused) != n + 4) continue;
    Mv m; m.up = 1; m.k = 2;
    m.a[0] = n; m.a[1] = over; m.a[2] = n + 1; m.a[3] = 1 - over;
    D back;
    if (!apply(y, m, back) || back != d) continue;
    d = y;
    path.push_back({m, x});
    return;
  }
}

void settle(Box &x, Path &path, int slides) {
  for (int q = 0; q < slides; q++) {
    while (reduce(x, path));
    if (!slide(x, path)) break;
  }
  while (reduce(x, path));
}

void wander(Box &x, Path &path) {
  for (int i = pick(4); i--;) {
    push(x, path);
    for (int j = pick(4); j--;) slide(x, path);
  }
  for (int j = pick(20); j--;) slide(x, path);
  if (pick(2)) swap_ends(x, pick(2), path);
  settle(x, path, 30);
}

struct Node { Box x; int parent; Path path; };

struct Pool {
  int slack;
  vector<Node> nodes;
  unordered_map<string, int> seen;
  vector<vector<int>> sized;
  size_t least = 99;

  int add(const Box &x, int parent, const Path &path) {
    int id = nodes.size();
    if (!seen.emplace(key(x), id).second) return -1;
    nodes.push_back({x, parent, path});
    size_t n = x.d.size() + x.box;
    if (sized.size() <= n) sized.resize(n + 1);
    sized[n].push_back(id);
    least = min(least, n);
    return id;
  }

  int step() {
    size_t n = least;
    while (pick(3) == 0 && n < least + slack) n++;
    if (n >= sized.size() || sized[n].empty()) n = least;
    int from = sized[n][pick(sized[n].size())];
    Box x = nodes[from].x;
    Path path;
    wander(x, path);
    return x.d.size() + x.box <= least + slack ? add(x, from, path) : -1;
  }

  size_t length(int id) const {
    size_t n = 0;
    for (; id >= 0; id = nodes[id].parent) n += nodes[id].path.size();
    return n;
  }

  void print(int id) const {
    vector<int> ids;
    for (; id >= 0; id = nodes[id].parent) ids.push_back(id);
    Path all = {{Mv(), nodes[ids.back()].x}};
    for (auto it = ids.rbegin(); it != ids.rend(); it++)
      all.insert(all.end(), nodes[*it].path.begin(), nodes[*it].path.end());
    map<D, size_t> last;
    for (size_t i = 0; i < all.size(); i++) last[all[i].b.d] = i;
    printf("[");
    Mv m;
    for (size_t i = 0; i < all.size();) {
      const int *a = m.a;
      printf("%s{\"up\":%d,\"k\":%d,\"a\":[%d,%d,%d,%d,%d,%d],\"box\":%d,\"d\":", i ? "," : "", m.up, m.k,
             a[0], a[1], a[2], a[3], a[4], a[5], (int)all[i].b.box);
      pd(all[i].b.d);
      printf("}");
      i = last[all[i].b.d] + 1;
      if (i < all.size()) m = all[i].m;
    }
    printf("]");
  }
};

#ifndef BOXWALK
int main(int n, char **v) {
  string mode = v[1];
  axis_ = atoi(v[4]);
  double limit = atof(v[5]);
  rng.seed(atoi(v[6]));
  sealed_ = n > 7 && string(v[7]) == "sealed";
  auto start = chrono::steady_clock::now();
  auto late = [&] { return chrono::duration<double>(chrono::steady_clock::now() - start).count() > limit; };
  Box first, second;
  first.d = rd(v[2]);
  if (mode == "path") {
    bool two = v[3][0] != '-';
    Pool p[2] = {{4}, {4}};
    int meet[2] = {-1, -1};
    p[0].add(first, -1, {});
    if (two) {
      second.d = rd(v[3]);
      p[1].add(second, -1, {});
      auto it = p[0].seen.find(key(second));
      if (it != p[0].seen.end()) meet[0] = meet[1] = 0;
    }
    for (long i = 0; meet[0] < 0 && !late(); i++) {
      int s = two ? i & 1 : 0, id = p[s].step();
      if (id < 0) continue;
      if (!two) { if (p[0].nodes[id].x.d.empty()) meet[0] = id; continue; }
      auto it = p[1 - s].seen.find(key(p[s].nodes[id].x));
      if (it != p[1 - s].seen.end()) { meet[s] = id; meet[1 - s] = it->second; }
    }
    if (meet[0] < 0) {
      printf("null\n");
      fprintf(stderr, "least %zu %zu, seen %zu %zu\n", p[0].least, p[1].least, p[0].seen.size(), p[1].seen.size());
      return 1;
    }
    printf("{\"f\":"); p[0].print(meet[0]);
    printf(",\"b\":"); if (two) p[1].print(meet[1]); else printf("null");
    printf("}\n");
    return 0;
  }
  second.d = rd(v[3]);
  Pool a{5}, b{5};
  Box best;
  int crossing = -1;
  size_t cost = SIZE_MAX;
  auto attempt = [&](int id) {
    const Box x = a.nodes[id].x;
    if (!x.box) return;
    for (int c = 1; c < (int)x.d.size(); c++)
      for (int again = 0; again < 2; again++) {
        Box e = x;
        e.d[c] = rot(x.d[c], 1);
        Path path;
        settle(e, path, 12);
        auto it = b.seen.find(key(e));
        if (it == b.seen.end()) continue;
        size_t now = a.length(id) + path.size() + b.length(it->second);
        if (now < cost) { cost = now; best = x; crossing = c; }
      }
  };
  b.add(second, -1, {});
  attempt(a.add(first, -1, {}));
  for (long it = 0; !late(); it++) {
    if (it % 3 == 0) { b.step(); continue; }
    int id = a.step();
    if (id >= 0) attempt(id);
  }
  if (crossing < 0) {
    printf("null\n");
    fprintf(stderr, "least %zu %zu, seen %zu %zu\n", a.least, b.least, a.seen.size(), b.seen.size());
    return 1;
  }
  printf("{\"pd\":");
  pd(best.d);
  printf(",\"change\":%d,\"cost\":%zu}\n", crossing, cost);
}
#endif

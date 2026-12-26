// Find small diagrams in which one crossing change turns the knot of A into that of B.
// usage: changewalk A B seconds seed. A and B are PD codes as flat lists of numbers.
// Random walks collect diagrams of both knots. In each new diagram of A, every crossing
// is changed in turn, and the result is reduced and looked up among the diagrams of B.
// Prints the diagram and crossing with the shortest path found, as JSON, or null.
#define CHANGEWALK
#include "movewalk.cpp"

struct Pool {
  vector<Node> nodes;
  unordered_map<string, int> seen;
  vector<vector<int>> sized;
  size_t least = 99;

  int add(const D &d, int parent, const Path &path) {
    int id = nodes.size();
    if (!seen.emplace(canon(d), id).second) return -1;
    nodes.push_back({d, parent, path});
    if (sized.size() <= d.size()) sized.resize(d.size() + 1);
    sized[d.size()].push_back(id);
    least = min(least, d.size());
    return id;
  }

  // One walk, keeping diagrams at most 6 crossings above the smallest.
  int step() {
    const int slack = 6;
    size_t n = least;
    while (pick(3) == 0 && n < least + slack) n++;
    if (n >= sized.size() || sized[n].empty()) n = least;
    int from = sized[n][pick(sized[n].size())];
    D d = nodes[from].d;
    Path path;
    for (int i = pick(3); i--;) {
      push(d, path);
      for (int j = pick(4); j--;) slide(d, path);
    }
    for (int j = pick(20); j--;) slide(d, path);
    settle(d, path, 30);
    return d.size() <= least + slack ? add(d, from, path) : -1;
  }

  static void settle(D &d, Path &path, int slides) {
    for (int q = 0; q < slides; q++) {
      while (reduce(d, path));
      if (!slide(d, path)) break;
    }
    while (reduce(d, path));
  }

  size_t length(int id) const {
    size_t n = 0;
    for (; id >= 0; id = nodes[id].parent) n += nodes[id].path.size();
    return n;
  }
};

int main(int, char **v) {
  double limit = atof(v[3]);
  rng.seed(atoi(v[4]));
  Pool a, b;
  D best;
  int crossing = -1;
  size_t cost = SIZE_MAX;
  auto attempt = [&](int id) {
    const D d = a.nodes[id].d;
    for (int c = 0; c < (int)d.size(); c++)
      for (int again = 0; again < 2; again++) {
        D e = d;
        e[c] = rot(d[c], 1);
        Path path;
        Pool::settle(e, path, 12);
        auto it = b.seen.find(canon(e));
        if (it == b.seen.end()) continue;
        size_t now = a.length(id) + path.size() + b.length(it->second);
        if (now < cost) { cost = now; best = d; crossing = c; }
      }
  };
  b.add(rd(v[2]), -1, {});
  attempt(a.add(rd(v[1]), -1, {}));
  auto start = chrono::steady_clock::now();
  for (long it = 0; chrono::duration<double>(chrono::steady_clock::now() - start).count() < limit; it++) {
    if (it % 3 == 0) { b.step(); continue; }
    int id = a.step();
    if (id >= 0) attempt(id);
  }
  if (crossing < 0) { printf("null\n"); return 1; }
  printf("{\"pd\":");
  pd(best);
  printf(",\"change\":%d}\n", crossing);
}

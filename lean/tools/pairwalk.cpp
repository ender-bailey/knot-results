// Shrink a diagram in which one crossing change matters, keeping that crossing.
// usage: pairwalk A crossing seconds seed. A is a PD code as a flat list of numbers.
// A random walk makes the same Reidemeister moves on the diagram and on its changed
// version, so every diagram it reaches does the same job. Prints the smallest one and
// its crossing as JSON. Use it when changewalk finds nothing.
#define MOVEWALK
#define CHANGEWALK
#include "movewalk.cpp"

struct Pair { D d, e; };

// The one crossing where the diagrams differ, by a quarter turn, or -1.
int marked(const Pair &p) {
  int at = -1;
  if (p.d.size() != p.e.size()) return -1;
  for (int i = 0; i < (int)p.d.size(); i++) {
    if (p.d[i] == p.e[i] || p.d[i] == rot(p.e[i], 2)) continue;
    if (at >= 0 || (p.d[i] != rot(p.e[i], 1) && p.d[i] != rot(p.e[i], 3))) return -1;
    at = i;
  }
  return at;
}

bool both(Pair &p, const Mv &m) {
  Pair next;
  if (!apply(p.d, m, next.d) || !apply(p.e, m, next.e) || marked(next) < 0) return false;
  p = next;
  return true;
}

bool reduce(Pair &p) {
  int n = 4 * p.d.size();
  Adj a(p.d);
  for (int q = 0, s = pick(n); q < n; q++, s = (s + 1) % n)
    if (both(p, kink(s)) || both(p, face(a, s, 2))) return true;
  return false;
}

bool slide(Pair &p) {
  int n = 4 * p.d.size();
  Adj a(p.d);
  for (int q = 0, s = pick(n); q < n; q++, s = (s + 1) % n)
    if (both(p, face(a, s, 3))) return true;
  return false;
}

void push(Pair &p) {
  int at = marked(p);
  Path path;
  push(p.d, path);
  if (path.empty()) return;
  // Pushing only adds crossings at the end and renames edges, so the change is redone.
  p.e = p.d;
  p.e[at] = rot(p.d[at], 1);
}

int main(int, char **v) {
  const size_t slack = 6;
  double limit = atof(v[3]);
  rng.seed(atoi(v[4]));
  Pair first;
  first.d = first.e = rd(v[1]);
  int at = atoi(v[2]);
  first.e[at] = rot(first.d[at], 1);
  vector<vector<Pair>> sized(first.d.size() + 1);
  unordered_map<string, int> seen;
  size_t least = first.d.size();
  sized[least].push_back(first);
  auto start = chrono::steady_clock::now();
  while (chrono::duration<double>(chrono::steady_clock::now() - start).count() < limit) {
    size_t n = least;
    while (pick(3) == 0 && n < least + slack) n++;
    if (n >= sized.size() || sized[n].empty()) n = least;
    Pair p = sized[n][pick(sized[n].size())];
    for (int i = pick(3); i--;) {
      push(p);
      for (int j = pick(4); j--;) slide(p);
    }
    for (int j = pick(20); j--;) slide(p);
    for (int q = 0; q < 30; q++) {
      while (reduce(p));
      if (!slide(p)) break;
    }
    while (reduce(p));
    n = p.d.size();
    if (n > least + slack || n >= sized.size()) continue;
    if (!seen.emplace(canon(p.d) + "/" + canon(p.e), 1).second) continue;
    least = min(least, n);
    sized[n].push_back(p);
  }
  const Pair &best = sized[least][0];
  printf("{\"pd\":");
  pd(best.d);
  printf(",\"change\":%d}\n", marked(best));
}

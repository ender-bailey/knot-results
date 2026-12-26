// Embeddings of a positive definite lattice G of rank g into Z^(g+2r), used by embeddings.py.
//
// We want G = W W^T + 2 V V^T with W integral of size g x g and V of size g x r,
// where the rows of (W | V) are linearly independent modulo every prime p with
// p^2 | det G, and exactly n columns v of V have <l, v> odd. Here l is the
// solution of G l = diag(G) modulo 2.
//
// Input, one job per line:  id g r n limit  G(row major)  l  #primes primes...
// Output, one line per job: id none|limit nodes   or   id found nodes  rows of (V | W)
#include <algorithm>
#include <cstdio>
#include <vector>
using namespace std;
typedef vector<int> Row;

static int g, r, n, cols;
static long long nodes, limit_;
static vector<Row> G, M;            // M[k] = row k, doubled columns first
static Row ell, primes, group_;     // group_[c] = first column with the same entries so far
static vector<Row> tail;            // tail[j][c] = weighted norm of row j from column c on
static bool found, stopped;

static inline int weight(int c) { return c < r ? 2 : 1; }

static bool independent(int p) {
    vector<Row> a = M;
    for (auto &row : a) for (int &x : row) x = ((x % p) + p) % p;
    int rank = 0;
    for (int c = 0; c < cols && rank < g; c++) {
        int k = rank;
        while (k < g && !a[k][c]) k++;
        if (k == g) continue;
        swap(a[k], a[rank]);
        int inv = 1;
        while (inv * a[rank][c] % p != 1) inv++;
        for (int i = rank + 1; i < g; i++) if (a[i][c]) {
            int f = a[i][c] * inv % p;
            for (int d = c; d < cols; d++) a[i][d] = ((a[i][d] - f * a[rank][d]) % p + p) % p;
        }
        rank++;
    }
    return rank == g;
}

static bool leaf() {
    int odd = 0;
    for (int c = 0; c < r; c++) {
        int t = 0;
        for (int k = 0; k < g; k++) t += ell[k] * M[k][c];
        odd += t & 1;
    }
    if (odd != n) return false;
    for (int p : primes) if (!independent(p)) return false;
    return true;
}

static void row(int k);

static void fill(int k, int c, int norm, Row &ip) {
    if (found || stopped) return;
    if (++nodes > limit_) { stopped = true; return; }
    for (int j = 0; j < k; j++)
        if ((long long)ip[j] * ip[j] > (long long)norm * tail[j][c]) return;
    if (c == cols) {
        if (norm == 0) {
            Row old = group_;
            for (int d = 0; d < cols; d++) {  // split the groups by the new entry
                int e = old[d];
                while (e < d && !(old[e] == old[d] && M[k][e] == M[k][d])) e++;
                group_[d] = e;
            }
            row(k + 1);
            if (!found) group_ = old;
        }
        return;
    }
    int w = weight(c), top = 0;
    while (w * (top + 1) * (top + 1) <= norm) top++;
    int low = -top;
    bool fresh = true;  // a column of zeros may still change sign
    for (int j = 0; j < k; j++) if (M[j][c]) { fresh = false; break; }
    if (fresh) low = 0;
    if (group_[c] != c) {  // equal columns: entries do not increase
        int d = c - 1;
        while (group_[d] != group_[c]) d--;
        top = min(top, M[k][d]);
    }
    for (int x = top; x >= low; x--) {
        M[k][c] = x;
        if (x) for (int j = 0; j < k; j++) ip[j] -= w * x * M[j][c];
        fill(k, c + 1, norm - w * x * x, ip);
        if (found || stopped) return;
        if (x) for (int j = 0; j < k; j++) ip[j] += w * x * M[j][c];
    }
    M[k][c] = 0;
}

static void row(int k) {
    if (k == g) { found = leaf(); return; }
    if (k > 0) {
        tail[k - 1].assign(cols + 1, 0);
        for (int c = cols - 1; c >= 0; c--)
            tail[k - 1][c] = tail[k - 1][c + 1] + weight(c) * M[k - 1][c] * M[k - 1][c];
    }
    Row ip(G[k].begin(), G[k].begin() + k);
    fill(k, 0, G[k][k], ip);
}

int main() {
    int id;
    while (scanf("%d %d %d %d %lld", &id, &g, &r, &n, &limit_) == 5) {
        cols = g + r;
        G.assign(g, Row(g)); ell.assign(g, 0);
        for (auto &line : G) for (int &x : line) if (scanf("%d", &x) != 1) return 1;
        for (int &x : ell) if (scanf("%d", &x) != 1) return 1;
        int count;
        if (scanf("%d", &count) != 1) return 1;
        primes.assign(count, 0);
        for (int &x : primes) if (scanf("%d", &x) != 1) return 1;
        M.assign(g, Row(cols, 0)); tail.assign(g, Row(cols + 1, 0));
        group_.assign(cols, 0);
        for (int c = 0; c < cols; c++) group_[c] = c < r ? 0 : r;
        nodes = 0; found = stopped = false;
        row(0);
        printf("%d %s %lld", id, found ? "found" : stopped ? "limit" : "none", nodes);
        if (found) for (auto &line : M) for (int x : line) printf(" %d", x);
        printf("\n");
        fflush(stdout);
    }
}

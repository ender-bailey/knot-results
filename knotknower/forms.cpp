// Owens' correction term test by listing forms, for r = 2 to 6. Used by embeddings.py
// where no lattice is known. Same conventions as obstructions.py: _forms and _realised.
//
// Every positive definite form of rank r <= 6 has a Minkowski reduced basis: Q11 <= ... <= Qrr,
// 2|Qij| <= Qii for i < j, Q1j >= 0, and Q11...Qrr <= gamma det. By Minkowski's second theorem the
// successive minima have product <= h det with h = 4/3, 2, 4, 8, 64/3 (Hermite's constants to the
// power r). Qii is the i-th minimum for i <= 4, and at most (5/4)^(i-4) times it after that
// (van der Waerden), so gamma = 4/3, 2, 4, 10, 125/3.
//
// Input, one job per line: id det r n limit #moduli moduli... table (row major, 4 det d)
// A job stops after `limit` forms, or 2000 times as many candidates for a form.
// Output: id none|found|limit forms
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
typedef long long ll;

static int r, need;
static ll det, limit_, forms, work;
static vector<ll> moduli, table_;
static unordered_map<ll, vector<int>> residues;
static ll Q[6][6];
static bool found, stopped;
static double bound_;
static ll minor_, last_[6][6];  // the leading block of size r-1: determinant and adjugate
static vector<vector<vector<int>>> frames_cache;
static map<int, int> frames_index;

static ll mod(ll a, ll m) { a %= m; return a < 0 ? a + m : a; }

static ll determinant(int k) {  // leading k x k minor, fraction free elimination
    __int128 a[6][6], prev = 1;
    for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) a[i][j] = Q[i][j];
    for (int c = 0; c + 1 < k; c++) {
        if (a[c][c] <= 0) return 0;  // not positive definite
        for (int i = c + 1; i < k; i++) for (int j = c + 1; j < k; j++)
            a[i][j] = (a[i][j] * a[c][c] - a[i][c] * a[c][j]) / prev;
        prev = a[c][c];
    }
    return (ll)a[k - 1][k - 1];
}

static void adjugate(ll A[6][6], int r) {  // of the leading r x r block
    for (int i = 0; i < r; i++) for (int j = 0; j <= i; j++) {
        __int128 a[6][6], prev = 1; int m = r - 1, sign = (i + j) & 1 ? -1 : 1; bool zero = false;
        for (int x = 0, p = 0; x < r; x++) if (x != i) {
            for (int y = 0, q = 0; y < r; y++) if (y != j) a[p][q++] = Q[x][y];
            p++;
        }
        for (int c = 0; c + 1 < m && !zero; c++) {
            int k = c;
            while (k < m && a[k][c] == 0) k++;
            if (k == m) { zero = true; break; }
            if (k != c) { for (int y = 0; y < m; y++) swap(a[k][y], a[c][y]); sign = -sign; }
            for (int x = c + 1; x < m; x++) for (int y = c + 1; y < m; y++)
                a[x][y] = (a[x][y] * a[c][c] - a[x][c] * a[c][y]) / prev;
            prev = a[c][c];
        }
        A[i][j] = A[j][i] = zero ? 0 : sign * (ll)a[m - 1][m - 1];
    }
}

// All unordered bases of F_2^r that are orthonormal for Q modulo 2, as bit masks.
static const vector<vector<int>> &frames() {
    int code = 0;
    for (int i = 0; i < r; i++) for (int j = 0; j <= i; j++) code = 2 * code + (Q[i][j] & 1);
    auto it = frames_index.find(code);
    if (it != frames_index.end()) return frames_cache[it->second];
    int size = 1 << r;
    vector<vector<int>> out;
    auto form = [&](int u, int v) {
        int t = 0;
        for (int i = 0; i < r; i++) if (u >> i & 1) for (int j = 0; j < r; j++) if (v >> j & 1) t ^= Q[i][j] & 1;
        return t;
    };
    vector<int> now;
    auto rec = [&](auto &self, int from) -> void {
        if ((int)now.size() == r) { out.push_back(now); return; }
        for (int v = from; v < size; v++) {
            if (!form(v, v)) continue;
            bool ok = true;
            for (int u : now) if (form(u, v)) { ok = false; break; }
            if (!ok) continue;
            now.push_back(v); self(self, v + 1); now.pop_back();
        }
    };
    rec(rec, 1);
    frames_index[code] = frames_cache.size();
    frames_cache.push_back(out);
    return frames_cache.back();
}

static int add(int g, int h) {
    int out = 0, scale = 1;
    for (int i = (int)moduli.size() - 1; i >= 0; i--) {
        int m = moduli[i], a = g % m + h % m;
        out += (a >= m ? a - m : a) * scale;
        scale *= m; g /= m; h /= m;
    }
    return out;
}

static int multiple(ll k, int g) {
    int out = 0; ll scale = 1;
    for (int i = (int)moduli.size() - 1; i >= 0; i--) {
        ll m = moduli[i];
        out += mod(k * (g % m), m) * scale;
        scale *= m; g /= m;
    }
    return out;
}

static vector<int> sums_;  // addition table for small groups
static inline int plus_(int g, int h) { return sums_.empty() ? add(g, h) : sums_[g * det + h]; }

struct Partial {  // a vector z in the span of the first unit vectors: z A z, z A, its class, z modulo 2
    ll q = 0, line[6] = {0, 0, 0, 0, 0, 0};
    int g = 0, odd = 0;
};

static inline int offset(const vector<int> &frame, int odd, const int *m) {
    int k = 0;
    for (int i = 0; i < r; i++) k += (__builtin_popcount(frame[i] & odd) + m[i]) & 1;
    return k;
}

static void test() {
    if (++forms > limit_) { stopped = true; return; }
    ll A[6][6]; bool ready = false;
    vector<vector<int>> all = frames();
    for (auto &frame : all) {
        int m[6], n = 0;
        for (int i = 0; i < r; i++) {
            ll q = 0;
            for (int a = 0; a < r; a++) if (frame[i] >> a & 1) for (int b = 0; b < r; b++) if (frame[i] >> b & 1) q += Q[a][b];
            m[i] = ((q + 1) / 2) & 1; n += !m[i];
        }
        if (n != need) continue;
        if (!ready) { adjugate(A, r); ready = true; }
        auto energy = [&](const ll *z) {
            ll s = 0; int odd = 0, k = 0;
            for (int i = 0; i < r; i++) { if (z[i] & 1) odd |= 1 << i; for (int j = 0; j < r; j++) s += z[i] * A[i][j] * z[j]; }
            for (int i = 0; i < r; i++) k += (__builtin_popcount(frame[i] & odd) + m[i]) & 1;
            return 2 * s + 2 * det * (k - r);
        };
        int image[6];
        ll z[6];
        auto fits = [&](const vector<ll> &box) {
            auto go = [&](auto &self, int i, int g) -> bool {
                if (i == r) return energy(z) >= table_[g];
                int step = image[i], h = add(g, multiple(-box[i], step));
                for (z[i] = -box[i]; z[i] <= box[i]; z[i]++) {
                    if (!self(self, i + 1, h)) return false;
                    h = plus_(h, step);
                }
                return true;
            };
            return go(go, 0, 0);
        };
        // Images of the unit vectors, one at a time. After each, check the inequality and the
        // congruence for all vectors with entries -1, 0, 1 so far; z and -z behave alike.
        static vector<Partial> part[7];
        part[0].assign(1, Partial());
        auto extend = [&](auto &self, int i) -> bool {
            if (i == r) {
                vector<ll> box(r);
                for (int j = 0; j < r; j++) box[j] = min((ll)2, Q[j][j] + 1);
                if (!fits(box)) return false;
                for (int j = 0; j < r; j++) box[j] = min(Q[j][j] + 1, det);
                return fits(box);
            }
            ll e = 2 * A[i][i] + 2 * det * (offset(frame, 1 << i, m) - r);
            auto it = residues.find(mod(e, 8 * det));
            if (it == residues.end()) return false;
            vector<ll> value(part[i].size());
            for (size_t v = 0; v < value.size(); v++) {
                const Partial &x = part[i][v];
                value[v] = 2 * (x.q + 2 * x.line[i] + A[i][i]) + 2 * det * (offset(frame, x.odd | 1 << i, m) - r);
            }
            for (int g : it->second) {
                bool ok = true;
                for (size_t v = 0; v < value.size() && ok; v++) {
                    ll t = table_[plus_(g, part[i][v].g)];
                    ok = value[v] >= t && (value[v] - t) % (8 * det) == 0;
                }
                if (!ok) continue;
                image[i] = g;
                part[i + 1].clear();
                for (const Partial &x : part[i]) for (int c = -1; c <= 1; c++) {
                    Partial y = x;
                    y.q += c * 2 * x.line[i] + c * c * A[i][i];
                    if (c) y.odd |= 1 << i;
                    for (int j = 0; j < r; j++) y.line[j] += c * A[i][j];
                    if (c) y.g = plus_(x.g, c > 0 ? g : multiple(-1, g));
                    part[i + 1].push_back(y);
                }
                if (self(self, i + 1)) return true;
            }
            return false;
        };
        if (extend(extend, 0)) { found = true; return; }
    }
}

static void column(int k, int i, double product);

static void diagonal(int k, double product) {  // choose Q[k][k], then the entries above the next one
    if (found || stopped) return;
    if (k == r - 1) {
        if (++work > 2000 * limit_) { stopped = true; return; }
        // det Q = minor * Qrr - x adj x, where x is the last column.
        ll top = det, minor = minor_;
        for (int i = 0; i < k; i++) {
            ll t = 0;
            for (int j = 0; j < k; j++) t += last_[i][j] * Q[j][k];
            top += t * Q[i][k];
        }
        if (top % minor) return;
        Q[k][k] = top / minor;
        if (Q[k][k] >= Q[k - 1][k - 1]) test();
        return;
    }
    ll low = k ? Q[k - 1][k - 1] : 1;
    for (int i = 0; i < k; i++) while (low < 2 * llabs(Q[i][k])) low++;
    for (ll q = low; product * pow((double)q, r - k) <= bound_; q++) {
        Q[k][k] = q;
        if (determinant(k + 1) <= 0) continue;
        if (k == r - 2) {
            minor_ = determinant(r - 1);
            if (r > 2) adjugate(last_, r - 1); else last_[0][0] = 1;
        }
        column(k + 1, 0, product * q);
        if (found || stopped) return;
    }
}

static void column(int k, int i, double product) {
    if (i == k) { diagonal(k, product); return; }
    ll half = Q[i][i] / 2;
    for (ll x = i ? -half : 0; x <= half; x++) {
        Q[i][k] = Q[k][i] = x;
        column(k, i + 1, product);
        if (found || stopped) return;
    }
}

int main() {
    int id, count;
    const double gamma[] = {0, 1, 4.0 / 3, 2, 4, 10, 125.0 / 3};
    while (scanf("%d %lld %d %d %lld %d", &id, &det, &r, &need, &limit_, &count) == 6) {
        moduli.assign(count, 0);
        for (ll &x : moduli) if (scanf("%lld", &x) != 1) return 1;
        table_.assign(det, 0);
        for (ll &x : table_) if (scanf("%lld", &x) != 1) return 1;
        residues.clear();
        for (int g = 0; g < det; g++) residues[mod(table_[g], 8 * det)].push_back(g);
        sums_.clear();
        if (det <= 3000) {
            vector<int> all(det * det);
            for (int g = 0; g < det; g++) for (int h = 0; h < det; h++) all[g * det + h] = add(g, h);
            sums_.swap(all);
        }
        forms = work = 0; found = stopped = false;
        bound_ = gamma[r] * det + 1e-6;
        diagonal(0, 1);
        printf("%d %s %lld\n", id, found ? "found" : stopped ? "limit" : "none", forms);
        fflush(stdout);
    }
}

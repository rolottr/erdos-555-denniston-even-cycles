#include <algorithm>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace std;

struct GF2 {
    int h, q, poly;
    vector<vector<int>> mul;
    vector<int> inv;

    GF2(int h_) : h(h_), q(1 << h_), mul(1 << h_, vector<int>(1 << h_, 0)), inv(1 << h_, 0) {
        if (h == 2) poly = 0b111;
        else if (h == 3) poly = 0b1011;
        else if (h == 4) poly = 0b10011;
        else if (h == 5) poly = 0b100101;
        else { cerr << "Unsupported h\n"; exit(1); }

        for (int a = 0; a < q; ++a) {
            for (int b = 0; b < q; ++b) {
                int r = 0, aa = a, bb = b;
                while (bb) {
                    if (bb & 1) r ^= aa;
                    aa <<= 1;
                    if (aa & q) aa ^= poly;
                    bb >>= 1;
                }
                mul[a][b] = r;
            }
        }
        for (int a = 1; a < q; ++a) {
            int cnt = 0;
            for (int b = 1; b < q; ++b) {
                if (mul[a][b] == 1) { inv[a] = b; cnt++; }
            }
            if (cnt != 1) { cerr << "Field axiom failure\n"; exit(1); }
        }
    }

    int trace(int a) const {
        int t = 0, cur = a;
        for (int i = 0; i < h; ++i) {
            t ^= cur;
            cur = mul[cur][cur];
        }
        return t;
    }

    int pick_beta() const {
        // Independently pick the LARGEST trace-1 element (different from Python's smallest!)
        for (int b = q - 1; b >= 1; --b) {
            if (trace(b) == 1) return b;
        }
        exit(1);
    }
};

struct BlockFinder {
    int N, timer = 0, max_block = 0;
    vector<vector<int>> adj;
    vector<int> disc, low, parent;
    vector<pair<int, int>> st;

    BlockFinder(int n) : N(n), adj(n), disc(n, -1), low(n, 0), parent(n, -1) {}

    void add_edge(int u, int v) {
        adj[u].push_back(v);
        adj[v].push_back(u);
    }

    void dfs(int u) {
        disc[u] = low[u] = timer++;
        for (int v : adj[u]) {
            if (disc[v] == -1) {
                parent[v] = u;
                st.push_back({u, v});
                dfs(v);
                low[u] = min(low[u], low[v]);
                if (low[u] >= disc[u] || low[v] >= disc[u]) {
                    if (low[v] >= disc[u]) {
                        set<int> verts;
                        while (true) {
                            auto e = st.back(); st.pop_back();
                            verts.insert(e.first);
                            verts.insert(e.second);
                            if (e.first == u && e.second == v) break;
                        }
                        max_block = max(max_block, (int)verts.size());
                    }
                }
            } else if (v != parent[u] && disc[v] < disc[u]) {
                st.push_back({u, v});
                low[u] = min(low[u], disc[v]);
            }
        }
    }

    int run() {
        for (int i = 0; i < N; ++i) {
            if (disc[i] == -1) dfs(i);
        }
        return max_block;
    }
};

// Direct brute-force simple cycle check on small graphs (independent of Tarjan!)
bool has_simple_cycle_dfs(int N, const vector<vector<int>>& adj, int target) {
    vector<char> vis(N, 0);
    for (int start = 0; start < N; ++start) {
        vis[start] = 1;
        auto rec = [&](auto&& self, int u, int depth) -> bool {
            if (depth == target) {
                for (int v : adj[u]) if (v == start) return true;
                return false;
            }
            for (int v : adj[u]) {
                if (v > start && !vis[v]) {
                    vis[v] = 1;
                    if (self(self, v, depth + 1)) { vis[v] = 0; return true; }
                    vis[v] = 0;
                }
            }
            return false;
        };
        if (rec(rec, start, 1)) return true;
        vis[start] = 0;
    }
    return false;
}

int main() {
    cout << "=== Independent C++17 Verifier for Erdos #555 ===\n";

    // 1. Verify Denniston maximal arcs (using LARGEST trace-1 beta, distinct from Python!)
    for (int h : {2, 3, 4, 5}) {
        GF2 gf(h);
        int q = gf.q;
        int beta = gf.pick_beta();
        for (int b = 1; b < h; ++b) {
            int r = 1 << b;
            vector<vector<int>> in_arc(q, vector<int>(q, 0));
            int sz = 0;
            for (int x = 0; x < q; ++x) {
                for (int y = 0; y < q; ++y) {
                    int val = gf.mul[x][x] ^ gf.mul[x][y] ^ gf.mul[beta][gf.mul[y][y]];
                    if (val == 0 && (x != 0 || y != 0)) { cerr << "Anisotropic failure\n"; return 1; }
                    if (val < r) { in_arc[x][y] = 1; sz++; }
                }
            }
            if (sz != q * r - q + r) { cerr << "Denniston size mismatch\n"; return 1; }
            // Check every line of AG(2, q)
            for (int c = 0; c < q; ++c) {
                int hit = 0;
                for (int y = 0; y < q; ++y) hit += in_arc[c][y];
                if (hit != 0 && hit != r) { cerr << "Vertical line failure\n"; return 1; }
            }
            for (int m = 0; m < q; ++m) {
                for (int d = 0; d < q; ++d) {
                    int hit = 0;
                    for (int x = 0; x < q; ++x) hit += in_arc[x][gf.mul[m][x] ^ d];
                    if (hit != 0 && hit != r) { cerr << "Sloped line failure\n"; return 1; }
                }
            }
            cout << "[PASS] C++ Denniston AG(2," << q << ") r=" << r << " (beta=" << beta << "): |D(H)|=" << sz << "\n";
        }
    }

    // 2. Verify Complement arc S = {x != 0, y != 0, y != x^2} for h = 2, 3, 4, 5
    for (int h : {2, 3, 4, 5}) {
        GF2 gf(h);
        int q = gf.q, r = q - 2;
        vector<vector<int>> in_s(q, vector<int>(q, 0));
        int sz = 0;
        for (int x = 1; x < q; ++x) {
            for (int y = 1; y < q; ++y) {
                if (y != gf.mul[x][x]) { in_s[x][y] = 1; sz++; }
            }
        }
        if (sz != q * q - 3 * q + 2) { cerr << "Complement size mismatch\n"; return 1; }
        for (int c = 0; c < q; ++c) {
            int hit = 0;
            for (int y = 0; y < q; ++y) hit += in_s[c][y];
            if (hit > r) { cerr << "Complement vertical fail\n"; return 1; }
        }
        for (int m = 0; m < q; ++m) {
            for (int d = 0; d < q; ++d) {
                int hit = 0;
                for (int x = 0; x < q; ++x) hit += in_s[x][gf.mul[m][x] ^ d];
                if (hit > r) { cerr << "Complement sloped fail\n"; return 1; }
            }
        }
        cout << "[PASS] C++ Complement AG(2," << q << ") r=" << r << ": |S|=" << sz << "\n";
    }

    // 3. Build explicit colorings and verify via Tarjan + direct DFS on small cases
    struct Case { string name; int h; int mode; int b; int m; int expN; bool brute; };
    vector<Case> cases = {
        {"baseline_R5_C6_r0",  2, 0, 0, 3,  21, true},
        {"baseline_R5_C8_r2",  2, 1, 1, 4,  27, true},
        {"new_R9_C6_r4",       3, 1, 2, 3,  37, true},
        {"new_R9_C8_r6",       3, 2, 0, 4,  51, true},
        {"new_R9_C14_r4",      3, 1, 2, 7, 101, false},
        {"new_R9_C16_r6",      3, 2, 0, 8, 115, false},
        {"new_R17_C6_r4",      4, 1, 2, 3,  69, true},
        {"new_R17_C10_r8",     4, 1, 3, 5, 137, false},
        {"new_R17_C16_r14",    4, 2, 0, 8, 227, false},
        {"new_R17_C26_r8",     4, 1, 3, 13, 393, false},
        {"new_R33_C18_r16",    5, 1, 4, 9, 529, false},
    };

    for (const auto& cs : cases) {
        GF2 gf(cs.h);
        int q = gf.q, k = q + 1;
        int s_base = (2 * cs.m - 2) / q;
        vector<vector<int>> in_s(q, vector<int>(q, 0));
        if (cs.mode == 1) {
            int beta = gf.pick_beta(), r = 1 << cs.b;
            for (int x = 0; x < q; ++x)
                for (int y = 0; y < q; ++y)
                    if ((gf.mul[x][x] ^ gf.mul[x][y] ^ gf.mul[beta][gf.mul[y][y]]) < r)
                        in_s[x][y] = 1;
        } else if (cs.mode == 2) {
            for (int x = 1; x < q; ++x)
                for (int y = 1; y < q; ++y)
                    if (y != gf.mul[x][x]) in_s[x][y] = 1;
        }
        vector<pair<int, int>> pts;
        for (int x = 0; x < q; ++x)
            for (int y = 0; y < q; ++y)
                for (int t = 0; t < s_base + in_s[x][y]; ++t)
                    pts.push_back({x, y});
        int nc = (int)pts.size();
        int N = nc + k;
        if (N != cs.expN) { cerr << "Vertex count mismatch on " << cs.name << "\n"; return 1; }
        vector<vector<int>> col(N, vector<int>(N, -1));
        for (int u = 0; u < nc; ++u) {
            for (int v = u + 1; v < nc; ++v) {
                int c;
                if (pts[u] == pts[v]) c = 0;
                else if (pts[u].first == pts[v].first) c = q;
                else c = gf.mul[pts[u].second ^ pts[v].second][gf.inv[pts[u].first ^ pts[v].first]];
                col[u][v] = col[v][u] = c;
            }
        }
        for (int c = 0; c < k; ++c)
            for (int v = 0; v < nc; ++v)
                col[nc + c][v] = col[v][nc + c] = c;
        for (int a = 0; a < k; ++a)
            for (int b = a + 1; b < k; ++b)
                col[nc + a][nc + b] = col[nc + b][nc + a] = a;

        int max_blk = 0;
        for (int c = 0; c < k; ++c) {
            BlockFinder bf(N);
            vector<vector<int>> adj(N);
            for (int u = 0; u < N; ++u)
                for (int v = u + 1; v < N; ++v)
                    if (col[u][v] == c) {
                        bf.add_edge(u, v);
                        adj[u].push_back(v);
                        adj[v].push_back(u);
                    }
            int mb = bf.run();
            max_blk = max(max_blk, mb);
            if (mb >= 2 * cs.m) { cerr << "Block size violation on " << cs.name << "\n"; return 1; }
            if (cs.brute && has_simple_cycle_dfs(N, adj, 2 * cs.m)) {
                cerr << "Brute DFS found C_{2m} on " << cs.name << "\n";
                return 1;
            }
        }
        cout << "[PASS] C++ " << cs.name << ": R_" << k << "(C_" << 2 * cs.m << ") >= " << (N + 1)
             << " (N=" << N << ", max_block=" << max_blk << (cs.brute ? ", brute_DFS=OK" : "") << ")\n";
    }

    // 4. Planted fault check: add 1 extra point to Denniston (28,4)-arc in AG(2,8) -> must create C_6!
    {
        GF2 gf(3);
        int q = 8, k = 9, beta = gf.pick_beta(), r = 4;
        vector<vector<int>> in_s(q, vector<int>(q, 0));
        for (int x = 0; x < q; ++x)
            for (int y = 0; y < q; ++y)
                if ((gf.mul[x][x] ^ gf.mul[x][y] ^ gf.mul[beta][gf.mul[y][y]]) < r)
                    in_s[x][y] = 1;
        bool added = false;
        for (int x = 0; x < q && !added; ++x)
            for (int y = 0; y < q && !added; ++y)
                if (!in_s[x][y]) { in_s[x][y] = 1; added = true; }
        vector<pair<int, int>> pts;
        for (int x = 0; x < q; ++x)
            for (int y = 0; y < q; ++y)
                if (in_s[x][y]) pts.push_back({x, y});
        int nc = (int)pts.size(), N = nc + k;
        bool caught = false;
        for (int c = 0; c < k; ++c) {
            vector<vector<int>> adj(N);
            for (int u = 0; u < nc; ++u)
                for (int v = u + 1; v < nc; ++v) {
                    int col_uv = (pts[u].first == pts[v].first) ? q
                        : gf.mul[pts[u].second ^ pts[v].second][gf.inv[pts[u].first ^ pts[v].first]];
                    if (col_uv == c) { adj[u].push_back(v); adj[v].push_back(u); }
                }
            for (int v = 0; v < nc; ++v) { adj[nc + c].push_back(v); adj[v].push_back(nc + c); }
            for (int b = c + 1; b < k; ++b) { adj[nc + c].push_back(nc + b); adj[nc + b].push_back(nc + c); }
            if (has_simple_cycle_dfs(N, adj, 6)) { caught = true; break; }
        }
        if (!caught) { cerr << "Planted fault C_6 was NOT detected!\n"; return 1; }
        cout << "[PASS] C++ planted fault (N=38 for R_9(C_6)) detected monochromatic C_6 by brute DFS.\n";
    }

    cout << "ALL C++ INDEPENDENT CHECKS PASSED.\n";
    return 0;
}

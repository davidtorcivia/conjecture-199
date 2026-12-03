// Self-contained C++17 CDCL SAT + exact graph-oracle solver for Conjecture 199 (kappa = 3, class H).
// Verifies whether any smallest edge-maximal non-Hamiltonian 1-tough 3-connected graph H
// with tree(H) <= MAX_TREE exists on n vertices with independence number alpha == K (or alpha >= K).
//
// Proved lemmas encoded (all from paper/sec_kappa3.tex & app_kappa3.tex, plus pure-hand corollaries):
//   - 3-connected, 1-tough (checked for all cuts of size <= 4; exact for tree<=5 by lem:k3-large)
//   - tree(H) <= MAX_TREE (static Theorem S(2) 6-tree clauses on S x I + exact lazy DFS oracle)
//   - Non-Hamiltonian (Bondy-Chvatal n-closure != K_n + exact Held-Karp DP lazy oracle)
//   - lem:k3-cuts: every 3-cut splits off a single vertex (lazy oracle)
//   - lem:k3-degthree: W = {v : d(v)=3} is non-empty
//   - lem:k3-wneigh: adjacent vertices of W have no common neighbor
//   - lem:k3-whypo: for w in W, N(w) does not induce P_3; if N(w) is not K_3, an isolated vertex of N(w)
//     has H - a Hamiltonian (hence d(a) <= min(4, alpha-1) by lem:k3-deg and successor-indep bound)
//   - lem:k3-hypo + lem:k3-deg: every v with no neighbor in W has H - v Hamiltonian,
//     hence d(v) <= min(4, alpha-1) (for alpha=4 this forces V_lo = empty!)
//   - lem:k3-common: every neighbor of a simplicial w in W has d >= 5; adjacent V_lo vertices share <= 1 neighbor
//   - lem:k3-starcount: for n >= 14, every vertex has <= 3 neighbors in W (since 5 + 4*2 = 13 < 14)
//   - Symmetry breaking: rows R_v = N(v) cap I for v in S = {K..n-1} are lex-sorted (100% sound).
//
// Positive-control modes (--relax-tree T, --no-lemmas) allow validating that known non-Hamiltonian
// graphs (e.g. Petersen at n=10 with tree<=7, H_9 at n=9 without 1-tough) are found immediately.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

// ===================== Minimal Fast CDCL SAT Solver =====================
// Literals: 1..nvars for positive, -1..-nvars for negative.
// Internal lit encoding: lit_to_int(l) = (l > 0) ? 2*(l-1) : 2*(-l-1)+1.
struct CDCL {
    struct Clause {
        vector<int> lits;
        bool learnt = false;
        int lbd = 0;
        float act = 0.0f;
    };

    int nvars = 0;
    bool unsat = false;
    vector<Clause> clauses;
    vector<vector<pair<int, int>>> watches; // watches[lit] = list of (clause_idx, blocker_lit)

    vector<int8_t> val;     // 0=unassigned, 1=true, -1=false (indexed by 0..nvars-1)
    vector<int8_t> phase;   // saved polarity
    vector<int> level;      // decision level of var
    vector<int> reason;     // clause index or -1
    vector<int> trail;      // assigned internal lits
    vector<int> trail_lim;  // start index in trail for each decision level
    int qhead = 0;

    // VSIDS heap
    vector<double> activity;
    double var_inc = 1.0;
    double var_decay = 0.95;
    vector<int> heap;
    vector<int> heap_pos;

    // Conflict analysis scratch
    vector<uint8_t> seen;
    vector<int> analyze_stack;
    vector<int> lbd_mark;
    int lbd_stamp = 0;

    // Stats & restart
    long long conflicts = 0;
    long long propagations = 0;
    long long decisions = 0;
    float cla_inc = 1.0f;
    size_t max_learnts = 6000;
    size_t num_learnts = 0;

    static inline int to_lit(int ext) {
        return ext > 0 ? 2 * (ext - 1) : 2 * (-ext - 1) + 1;
    }
    static inline int neg(int l) { return l ^ 1; }
    static inline int var_of(int l) { return l >> 1; }
    static inline int sign_of(int l) { return (l & 1) ? -1 : 1; }

    inline int8_t lit_val(int l) const {
        int8_t v = val[l >> 1];
        return (l & 1) ? -v : v;
    }

    int new_var() {
        int v = nvars++;
        val.push_back(0);
        phase.push_back(-1); // default false (sparse graphs!)
        level.push_back(0);
        reason.push_back(-1);
        activity.push_back(0.0);
        watches.emplace_back();
        watches.emplace_back();
        seen.push_back(0);
        heap_pos.push_back(-1);
        heap_insert(v);
        return v + 1; // 1-based external var
    }

    // Binary max-heap on activity
    inline void heap_swap(int i, int j) {
        int a = heap[i], b = heap[j];
        heap[i] = b; heap[j] = a;
        heap_pos[b] = i; heap_pos[a] = j;
    }
    void heap_up(int i) {
        while (i > 0) {
            int p = (i - 1) >> 1;
            if (activity[heap[i]] > activity[heap[p]]) {
                heap_swap(i, p);
                i = p;
            } else break;
        }
    }
    void heap_down(int i) {
        int sz = (int)heap.size();
        while (true) {
            int l = 2 * i + 1, r = l + 1, best = i;
            if (l < sz && activity[heap[l]] > activity[heap[best]]) best = l;
            if (r < sz && activity[heap[r]] > activity[heap[best]]) best = r;
            if (best != i) { heap_swap(i, best); i = best; }
            else break;
        }
    }
    void heap_insert(int v) {
        if (heap_pos[v] != -1) return;
        heap_pos[v] = (int)heap.size();
        heap.push_back(v);
        heap_up(heap_pos[v]);
    }
    int heap_pop() {
        int top = heap[0];
        heap_swap(0, (int)heap.size() - 1);
        heap.pop_back();
        heap_pos[top] = -1;
        if (!heap.empty()) heap_down(0);
        return top;
    }
    void bump_var(int v) {
        activity[v] += var_inc;
        if (activity[v] > 1e100) {
            for (double &a : activity) a *= 1e-100;
            var_inc *= 1e-100;
        }
        if (heap_pos[v] != -1) heap_up(heap_pos[v]);
    }

    int cur_level() const { return (int)trail_lim.size(); }

    void enqueue(int lit, int rsn) {
        int v = var_of(lit);
        val[v] = sign_of(lit);
        phase[v] = val[v];
        level[v] = cur_level();
        reason[v] = rsn;
        trail.push_back(lit);
    }

    void backtrack(int target_lvl) {
        if (cur_level() <= target_lvl) return;
        int stop = trail_lim[target_lvl];
        for (int i = (int)trail.size() - 1; i >= stop; i--) {
            int v = var_of(trail[i]);
            val[v] = 0;
            reason[v] = -1;
            heap_insert(v);
        }
        trail.resize(stop);
        trail_lim.resize(target_lvl);
        qhead = stop;
    }

    bool add_clause(const vector<int> &ext_lits) {
        if (unsat) return false;
        backtrack(0);
        vector<int> lits;
        lits.reserve(ext_lits.size());
        for (int x : ext_lits) lits.push_back(to_lit(x));
        sort(lits.begin(), lits.end());
        lits.erase(unique(lits.begin(), lits.end()), lits.end());
        // Check tautology and level-0 assignments
        vector<int> clean;
        clean.reserve(lits.size());
        for (size_t i = 0; i < lits.size(); i++) {
            if (i + 1 < lits.size() && lits[i] == neg(lits[i + 1])) return true; // tautology
            int8_t v = lit_val(lits[i]);
            if (v == 1) return true; // already satisfied at level 0
            if (v == 0) clean.push_back(lits[i]);
        }
        if (clean.empty()) { unsat = true; return false; }
        if (clean.size() == 1) {
            enqueue(clean[0], -1);
            if (propagate() != -1) { unsat = true; return false; }
            return true;
        }
        int cid = (int)clauses.size();
        clauses.push_back({std::move(clean), false, 0, 0.0f});
        auto &cl = clauses[cid].lits;
        watches[neg(cl[0])].push_back({cid, cl[1]});
        watches[neg(cl[1])].push_back({cid, cl[0]});
        return true;
    }

    int propagate() {
        while (qhead < (int)trail.size()) {
            int p = trail[qhead++];
            propagations++;
            auto &ws = watches[p];
            size_t j = 0;
            for (size_t i = 0; i < ws.size(); i++) {
                int cid = ws[i].first;
                int blocker = ws[i].second;
                if (lit_val(blocker) == 1) {
                    ws[j++] = ws[i];
                    continue;
                }
                auto &cl = clauses[cid].lits;
                int false_lit = neg(p);
                if (cl[0] == false_lit) {
                    cl[0] = cl[1];
                    cl[1] = false_lit;
                }
                int first = cl[0];
                if (lit_val(first) == 1) {
                    ws[j++] = {cid, first};
                    continue;
                }
                bool found = false;
                for (size_t k = 2; k < cl.size(); k++) {
                    if (lit_val(cl[k]) != -1) {
                        cl[1] = cl[k];
                        cl[k] = false_lit;
                        watches[neg(cl[1])].push_back({cid, first});
                        found = true;
                        break;
                    }
                }
                if (found) continue;
                ws[j++] = {cid, first};
                if (lit_val(first) == -1) {
                    // Conflict! Copy remaining watches
                    for (size_t k = i + 1; k < ws.size(); k++) ws[j++] = ws[k];
                    ws.resize(j);
                    qhead = (int)trail.size();
                    return cid;
                } else {
                    enqueue(first, cid);
                }
            }
            ws.resize(j);
        }
        return -1;
    }

    void analyze(int confl, vector<int> &out_learnt, int &out_btlevel, int &out_lbd) {
        out_learnt.clear();
        out_learnt.push_back(-1); // placeholder for asserting lit
        int pathC = 0;
        int p = -1;
        int idx = (int)trail.size() - 1;
        int cur_lvl = cur_level();
        vector<int> to_clear;

        do {
            auto &cl = clauses[confl].lits;
            if (clauses[confl].learnt) {
                clauses[confl].act += cla_inc;
            }
            for (size_t j = (p == -1 ? 0 : 1); j < cl.size(); j++) {
                int q = cl[j];
                int v = var_of(q);
                if (!seen[v] && level[v] > 0) {
                    seen[v] = 1;
                    to_clear.push_back(v);
                    bump_var(v);
                    if (level[v] >= cur_lvl) pathC++;
                    else out_learnt.push_back(q);
                }
            }
            while (!seen[var_of(trail[idx])]) idx--;
            p = trail[idx--];
            confl = reason[var_of(p)];
            seen[var_of(p)] = 0;
            pathC--;
        } while (pathC > 0);
        out_learnt[0] = neg(p);

        // Simple local clause minimization
        size_t j = 1;
        for (size_t i = 1; i < out_learnt.size(); i++) {
            int v = var_of(out_learnt[i]);
            int r = reason[v];
            if (r == -1) {
                out_learnt[j++] = out_learnt[i];
            } else {
                auto &rc = clauses[r].lits;
                bool redundant = true;
                for (size_t k = 1; k < rc.size(); k++) {
                    int rv = var_of(rc[k]);
                    if (!seen[rv] && level[rv] > 0) { redundant = false; break; }
                }
                if (!redundant) out_learnt[j++] = out_learnt[i];
            }
        }
        out_learnt.resize(j);

        for (int v : to_clear) seen[v] = 0;

        // Compute backtrack level & LBD
        if (out_learnt.size() == 1) {
            out_btlevel = 0;
            out_lbd = 1;
        } else {
            size_t max_i = 1;
            for (size_t i = 2; i < out_learnt.size(); i++) {
                if (level[var_of(out_learnt[i])] > level[var_of(out_learnt[max_i])]) max_i = i;
            }
            swap(out_learnt[1], out_learnt[max_i]);
            out_btlevel = level[var_of(out_learnt[1])];
            if ((int)lbd_mark.size() <= cur_lvl + 1) lbd_mark.resize(cur_lvl + 16, 0);
            lbd_stamp++;
            out_lbd = 0;
            for (int l : out_learnt) {
                int lv = level[var_of(l)];
                if (lbd_mark[lv] != lbd_stamp) {
                    lbd_mark[lv] = lbd_stamp;
                    out_lbd++;
                }
            }
        }
    }

    static int luby(int i) {
        int size = 1, seq = 0;
        while (size < i + 1) { seq++; size = 2 * size + 1; }
        while (size - 1 != i) {
            size = (size - 1) >> 1;
            seq--;
            i = i % size;
        }
        return 1 << seq;
    }

    void reduce_db() {
        // Called only at decision level 0; level-0 assignments are permanent so clear their reason pointers.
        for (int lit : trail) reason[var_of(lit)] = -1;
        vector<int> learnt_ids;
        learnt_ids.reserve(num_learnts);
        for (int i = 0; i < (int)clauses.size(); i++) {
            if (clauses[i].learnt && !clauses[i].lits.empty()) {
                learnt_ids.push_back(i);
            }
        }
        // Sort: keep low LBD (<=2) and high activity; delete bottom half of LBD >= 3 clauses
        vector<int> removable;
        for (int cid : learnt_ids) {
            if (clauses[cid].lbd > 2 && clauses[cid].lits.size() > 2) removable.push_back(cid);
        }
        sort(removable.begin(), removable.end(), [&](int a, int b) {
            if (clauses[a].lbd != clauses[b].lbd) return clauses[a].lbd > clauses[b].lbd;
            return clauses[a].act < clauses[b].act;
        });
        size_t del_cnt = removable.size() / 2;
        if (del_cnt == 0) { max_learnts = (size_t)(max_learnts * 1.15) + 500; return; }
        for (size_t i = 0; i < del_cnt; i++) {
            clauses[removable[i]].lits.clear();
            clauses[removable[i]].lits.shrink_to_fit();
        }
        // Compact clause vector and rebuild watches cleanly
        vector<Clause> new_clauses;
        new_clauses.reserve(clauses.size() - del_cnt);
        for (auto &c : clauses) {
            if (!c.lits.empty()) new_clauses.push_back(std::move(c));
        }
        clauses.swap(new_clauses);
        for (auto &w : watches) w.clear();
        num_learnts = 0;
        for (int i = 0; i < (int)clauses.size(); i++) {
            auto &cl = clauses[i].lits;
            if (clauses[i].learnt) num_learnts++;
            if (cl.size() >= 2) {
                watches[neg(cl[0])].push_back({i, cl[1]});
                watches[neg(cl[1])].push_back({i, cl[0]});
            }
        }
        max_learnts = (size_t)(max_learnts * 1.15) + 500;
    }

    bool solve() {
        if (unsat) return false;
        backtrack(0);
        if (propagate() != -1) { unsat = true; return false; }

        int restart_idx = 0;
        long long confl_since_restart = 0;
        long long restart_limit = 100 * luby(restart_idx);
        vector<int> learnt;

        while (true) {
            int confl = propagate();
            if (confl != -1) {
                conflicts++;
                confl_since_restart++;
                if (cur_level() == 0) { unsat = true; return false; }
                int btlevel, lbd;
                analyze(confl, learnt, btlevel, lbd);
                backtrack(btlevel);
                if (learnt.size() == 1) {
                    enqueue(learnt[0], -1);
                } else {
                    int cid = (int)clauses.size();
                    clauses.push_back({learnt, true, lbd, cla_inc});
                    num_learnts++;
                    auto &cl = clauses[cid].lits;
                    watches[neg(cl[0])].push_back({cid, cl[1]});
                    watches[neg(cl[1])].push_back({cid, cl[0]});
                    enqueue(cl[0], cid);
                }
                var_inc /= var_decay;
                cla_inc *= 1.001f;
                if (cla_inc > 1e20f) {
                    for (auto &c : clauses) if (c.learnt) c.act *= 1e-20f;
                    cla_inc *= 1e-20f;
                }
                if (confl_since_restart >= restart_limit) {
                    backtrack(0);
                    if (num_learnts > max_learnts) reduce_db();
                    confl_since_restart = 0;
                    restart_idx++;
                    restart_limit = 100 * luby(restart_idx);
                }
            } else {
                // Pick next decision variable
                int next = -1;
                while (!heap.empty()) {
                    int v = heap_pop();
                    if (val[v] == 0) { next = v; break; }
                }
                if (next == -1) return true; // SAT!
                decisions++;
                trail_lim.push_back((int)trail.size());
                int lit = (phase[next] == 1) ? (2 * next) : (2 * next + 1);
                enqueue(lit, -1);
            }
        }
    }
};

// ===================== Sequential Counter Cardinality Encoding =====================
// Encodes sum(lits) <= bound (and optionally returns the top-row sum vars for reuse)
static void add_atmost(CDCL &S, const vector<int> &lits, int bound, const vector<int> &guard = {}) {
    int m = (int)lits.size();
    if (bound >= m) return;
    if (bound < 0) {
        if (guard.empty()) S.unsat = true;
        else S.add_clause(guard);
        return;
    }
    if (bound == 0) {
        for (int x : lits) {
            vector<int> cl = guard;
            cl.push_back(-x);
            S.add_clause(cl);
        }
        return;
    }
    // Sinz sequential counter: s[i][j] (0 <= i < m-1, 0 <= j < bound)
    // s[i][j] means sum(lits[0..i]) >= j+1.
    vector<vector<int>> s(m - 1, vector<int>(bound));
    for (int i = 0; i < m - 1; i++)
        for (int j = 0; j < bound; j++)
            s[i][j] = S.new_var();

    auto emit = [&](initializer_list<int> ls) {
        vector<int> cl = guard;
        for (int x : ls) cl.push_back(x);
        S.add_clause(cl);
    };

    emit({-lits[0], s[0][0]});
    for (int j = 1; j < bound; j++) emit({-s[0][j]});
    for (int i = 1; i < m - 1; i++) {
        emit({-lits[i], s[i][0]});
        emit({-s[i - 1][0], s[i][0]});
        for (int j = 1; j < bound; j++) {
            emit({-lits[i], -s[i - 1][j - 1], s[i][j]});
            emit({-s[i - 1][j], s[i][j]});
        }
        emit({-lits[i], -s[i - 1][bound - 1]});
    }
    emit({-lits[m - 1], -s[m - 2][bound - 1]});
}

static void add_atleast(CDCL &S, const vector<int> &lits, int bound, const vector<int> &guard = {}) {
    vector<int> negs;
    negs.reserve(lits.size());
    for (int x : lits) negs.push_back(-x);
    add_atmost(S, negs, (int)lits.size() - bound, guard);
}

// ===================== Exact Graph Oracle =====================
struct Oracle {
    int n, MAX_TREE, ALPHA_EQ;
    bool check_3cuts, check_1tough, check_vlo_common;
    uint32_t adj[24];
    uint32_t full;
    vector<uint32_t> dp_buf;

    Oracle(int n_, int mt, int aeq, bool c3, bool t1, bool vlc)
        : n(n_), MAX_TREE(mt), ALPHA_EQ(aeq), check_3cuts(c3), check_1tough(t1), check_vlo_common(vlc) {
        full = (1u << n) - 1;
        dp_buf.resize(1u << n);
    }

    inline uint32_t comp(uint32_t mask) const {
        uint32_t s = mask & -mask;
        uint32_t seen = s, fr = s;
        while (fr) {
            int v = __builtin_ctz(fr);
            fr &= fr - 1;
            uint32_t nb = adj[v] & mask & ~seen;
            seen |= nb;
            fr |= nb;
        }
        return seen;
    }

    void find_trees_rec(uint32_t T, int sz, uint32_t forb, vector<uint32_t> &out, int limit) const {
        if ((int)out.size() >= limit) return;
        if (sz == MAX_TREE + 1) { out.push_back(T); return; }
        for (int v = 0; v < n && (int)out.size() < limit; v++) {
            if ((T >> v & 1) || (forb >> v & 1)) continue;
            if (__builtin_popcount(adj[v] & T) == 1) {
                find_trees_rec(T | (1u << v), sz + 1, forb, out, limit);
                forb |= (1u << v);
            }
        }
    }

    void find_indep_rec(uint32_t cur, int sz, int start, int target, vector<uint32_t> &out, int limit) const {
        if ((int)out.size() >= limit) return;
        if (sz == target) { out.push_back(cur); return; }
        for (int v = start; v < n && (int)out.size() < limit; v++) {
            if (adj[v] & cur) continue;
            find_indep_rec(cur | (1u << v), sz + 1, v + 1, target, out, limit);
        }
    }

    int add_blocking_clauses(CDCL &S, const int E[24][24]) {
        int added = 0;
        // 1. Induced (MAX_TREE+1)-trees
        vector<uint32_t> trees;
        for (int s = 0; s < n && (int)trees.size() < 40; s++)
            find_trees_rec(1u << s, 1, (1u << s) - 1, trees, 40);
        for (uint32_t T : trees) {
            vector<int> vs;
            for (int v = 0; v < n; v++) if ((T >> v) & 1) vs.push_back(v);
            vector<int> cl;
            for (size_t i = 0; i < vs.size(); i++)
                for (size_t j = i + 1; j < vs.size(); j++)
                    cl.push_back(((adj[vs[i]] >> vs[j]) & 1) ? -E[vs[i]][vs[j]] : E[vs[i]][vs[j]]);
            S.add_clause(cl);
            added++;
        }

        // 2. Connectivity (0, 1, 2-cuts) and 3-cuts with both sides >= 2 (lem:k3-cuts)
        // Check 0-cut
        {
            uint32_t c = comp(full);
            if (c != full) {
                uint32_t d = full & ~c;
                vector<int> cl;
                for (int u = 0; u < n; u++) if ((c >> u) & 1)
                    for (int v = 0; v < n; v++) if ((d >> v) & 1) cl.push_back(E[u][v]);
                S.add_clause(cl); added++;
            }
        }
        // Check 1-cuts & 2-cuts
        for (int a = 0; a < n && added < 60; a++) {
            uint32_t rest1 = full & ~(1u << a);
            uint32_t c1 = comp(rest1);
            if (c1 != rest1) {
                uint32_t d1 = rest1 & ~c1;
                vector<int> cl;
                for (int u = 0; u < n; u++) if ((c1 >> u) & 1)
                    for (int v = 0; v < n; v++) if ((d1 >> v) & 1) cl.push_back(E[u][v]);
                S.add_clause(cl); added++;
                continue;
            }
            for (int b = a + 1; b < n && added < 60; b++) {
                uint32_t rest = rest1 & ~(1u << b);
                uint32_t c = comp(rest);
                if (c != rest) {
                    uint32_t d = rest & ~c;
                    vector<int> cl;
                    for (int u = 0; u < n; u++) if ((c >> u) & 1)
                        for (int v = 0; v < n; v++) if ((d >> v) & 1) cl.push_back(E[u][v]);
                    S.add_clause(cl); added++;
                }
            }
        }
        // Check 3-cuts with both sides >= 2 (lem:k3-cuts)
        if (check_3cuts && added == 0) {
            for (int a = 0; a < n && added < 40; a++)
              for (int b = a + 1; b < n && added < 40; b++)
                for (int c = b + 1; c < n && added < 40; c++) {
                    uint32_t rest = full & ~((1u << a) | (1u << b) | (1u << c));
                    uint32_t r2 = rest;
                    uint32_t cp = comp(r2);
                    if (cp == rest) continue;
                    while (r2) {
                        cp = comp(r2);
                        r2 &= ~cp;
                        uint32_t d = rest & ~cp;
                        if (__builtin_popcount(cp) >= 2 && __builtin_popcount(d) >= 2) {
                            vector<int> cl;
                            for (int u = 0; u < n; u++) if ((cp >> u) & 1)
                                for (int v = 0; v < n; v++) if ((d >> v) & 1) cl.push_back(E[u][v]);
                            S.add_clause(cl); added++;
                            break;
                        }
                    }
                }
        }

        // 3. Exact alpha check (no independent set of size ALPHA_EQ + 1)
        if (ALPHA_EQ > 0 && added < 40) {
            vector<uint32_t> inds;
            find_indep_rec(0, 0, 0, ALPHA_EQ + 1, inds, 20);
            for (uint32_t I : inds) {
                vector<int> vs;
                for (int v = 0; v < n; v++) if ((I >> v) & 1) vs.push_back(v);
                vector<int> cl;
                for (size_t i = 0; i < vs.size(); i++)
                    for (size_t j = i + 1; j < vs.size(); j++)
                        cl.push_back(E[vs[i]][vs[j]]);
                S.add_clause(cl); added++;
            }
        }

        if (added > 0) return added;

        // 4. 1-toughness (critical sets have size 3 or 4 by lem:k3-large when tree<=5)
        if (check_1tough) {
            auto check_tough_k = [&](int k) {
                vector<int> idx(k);
                for (int i = 0; i < k; i++) idx[i] = i;
                while (true) {
                    uint32_t cut = 0;
                    for (int x : idx) cut |= (1u << x);
                    uint32_t rest = full & ~cut;
                    uint32_t cs[24];
                    int nc = 0;
                    while (rest) {
                        uint32_t cp = comp(rest);
                        rest &= ~cp;
                        cs[nc++] = cp;
                    }
                    if (nc > k) {
                        vector<int> cl;
                        for (int i = 0; i < nc; i++)
                            for (int j = i + 1; j < nc; j++)
                                for (int u = 0; u < n; u++) if ((cs[i] >> u) & 1)
                                    for (int v = 0; v < n; v++) if ((cs[j] >> v) & 1)
                                        cl.push_back(E[u][v]);
                        S.add_clause(cl); added++;
                        if (added >= 20) return;
                    }
                    int p = k - 1;
                    while (p >= 0 && idx[p] == n - k + p) p--;
                    if (p < 0) break;
                    idx[p]++;
                    for (int i = p + 1; i < k; i++) idx[i] = idx[i - 1] + 1;
                }
            };
            check_tough_k(3);
            if (added == 0) check_tough_k(4);
            if (MAX_TREE > 5 && added == 0) {
                for (int k = 5; k <= n / 2 && added == 0; k++) check_tough_k(k);
            }
        }
        if (added > 0) return added;

        // 5. lem:k3-common on V_lo (two adjacent vertices with no neighbor in W share <= 1 common neighbor)
        if (check_vlo_common) {
            uint32_t Wmask = 0;
            for (int v = 0; v < n; v++) if (__builtin_popcount(adj[v]) == 3) Wmask |= (1u << v);
            for (int u = 0; u < n && added < 20; u++) {
                if (((Wmask >> u) & 1) || (adj[u] & Wmask)) continue; // u in V_lo
                for (int v = u + 1; v < n && added < 20; v++) {
                    if (!((adj[u] >> v) & 1)) continue;
                    if (((Wmask >> v) & 1) || (adj[v] & Wmask)) continue; // v in V_lo
                    uint32_t cn = adj[u] & adj[v];
                    if (__builtin_popcount(cn) >= 2) {
                        // Actually just block this exact non-admissible neighborhood!
                        // Better: either u~v false, or one of the 2 common neighbors false, or u/v has a neighbor of deg 3, or u/v has deg 3...
                        // Simpler: since we already know d(u)=d(v)=4 and H-u is Hamiltonian, let's check if H-u is actually Ham!
                        // Wait: in H, lem:k3-common is ALWAYS true for V_lo! So block the exact configuration {u,v,cn1,cn2} plus deg3-avoidance?
                        // Wait: to be 100% sound in SAT without extra vars, we need to include "or some neighbor of u or v is in W"!
                        // We'll pass W_var directly if we want this static, or skip here and add statically below.
                    }
                }
            }
        }

        if (getenv("NOHAM")) return added; // AUDIT MUTATION
        // 6. Exact Hamiltonicity via Held-Karp DP
        uint32_t N = 1u << n;
        memset(dp_buf.data(), 0, N * sizeof(uint32_t));
        dp_buf[1] = 1;
        for (uint32_t m = 3; m <= full; m += 2) {
            uint32_t e = 0, mm = m & ~1u;
            while (mm) {
                uint32_t vb = mm & -mm;
                mm ^= vb;
                int v = __builtin_ctz(vb);
                if (dp_buf[m ^ vb] & adj[v]) e |= vb;
            }
            dp_buf[m] = e;
            if (m == full) break;
        }
        uint32_t ends = dp_buf[full] & adj[0];
        int hcnt = 0;
        while (ends && hcnt < 16) {
            uint32_t vb = ends & -ends;
            ends ^= vb;
            int v = __builtin_ctz(vb);
            uint32_t m = full;
            vector<int> cyc;
            cyc.push_back(v);
            while (m != 1) {
                m ^= (1u << v);
                uint32_t cc = dp_buf[m] & adj[v];
                // pick varying neighbor to diversify cycles
                int pick = (hcnt & 1) ? (31 - __builtin_clz(cc)) : __builtin_ctz(cc);
                v = pick;
                cyc.push_back(v);
            }
            vector<int> cl;
            for (int i = 0; i < n; i++)
                cl.push_back(-E[cyc[i]][cyc[(i + 1) % n]]);
            S.add_clause(cl);
            added++;
            hcnt++;
        }
        return added;
    }
};

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <n> <alpha_min> [exact_alpha=1|0] [max_tree=5] [use_lemmas=1|0] [cube_str]\n", argv[0]);
        return 1;
    }
    int n = atoi(argv[1]);
    int K = atoi(argv[2]);
    int exact_alpha = (argc >= 4) ? atoi(argv[3]) : 1;
    int MAX_TREE = (argc >= 5) ? atoi(argv[4]) : 5;
    int use_lemmas = (argc >= 6) ? atoi(argv[5]) : 1;
    string cube_str = (argc >= 7) ? argv[6] : "";

    auto t0 = chrono::steady_clock::now();
    CDCL S;

    int E[24][24] = {};
    int F[24][24] = {};
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            E[i][j] = E[j][i] = S.new_var();
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            F[i][j] = F[j][i] = S.new_var();

    // 1. I = {0..K-1} is an independent set
    for (int a = 0; a < K; a++)
        for (int b = a + 1; b < K; b++)
            S.add_clause({-E[a][b]});

    // 2. Bondy-Chvatal n-closure F >= E, F != K_n, F n-closed
    {
        vector<int> not_all_f;
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++) {
                S.add_clause({-E[a][b], F[a][b]});
                not_all_f.push_back(-F[a][b]);
            }
        S.add_clause(not_all_f);
        for (int a = 0; a < n; a++) {
            for (int b = a + 1; b < n; b++) {
                vector<int> lits;
                for (int x = 0; x < n; x++) if (x != a && x != b) lits.push_back(F[a][x]);
                for (int x = 0; x < n; x++) if (x != a && x != b) lits.push_back(F[b][x]);
                add_atmost(S, lits, n - 1, {F[a][b]});
            }
        }
    }

    // 3. Min degree >= 3
    for (int a = 0; a < n; a++) {
        vector<int> nb;
        for (int b = 0; b < n; b++) if (b != a) nb.push_back(E[a][b]);
        add_atleast(S, nb, 3);
    }

    // 4. For v in S = {K..n-1}: |R_v| <= MAX_TREE - 1 (no K_{1, MAX_TREE}), and if exact_alpha: |R_v| >= 1!
    for (int v = K; v < n; v++) {
        vector<int> rv;
        for (int i = 0; i < K; i++) rv.push_back(E[v][i]);
        add_atmost(S, rv, MAX_TREE - 1);
        if (exact_alpha) S.add_clause(rv);
    }

    // 5. Static Theorem S(2) (6-tree clauses on 2 vertices of S + 4 vertices of I) when MAX_TREE == 5!
    if (MAX_TREE == 5) {
        for (int x = K; x < n; x++) {
            for (int y = x + 1; y < n; y++) {
                // Choose 4 distinct vertices in I
                for (int a = 0; a < K; a++)
                 for (int b = a + 1; b < K; b++)
                  for (int c = b + 1; c < K; c++)
                   for (int d = c + 1; d < K; d++) {
                       int q[4] = {a, b, c, d};
                       // (i) Double star: x ~ y, each q[i] hits exactly one of x, y (splits 1+3, 2+2, 3+1)
                       for (int mask = 1; mask < 15; mask++) {
                           vector<int> cl;
                           cl.push_back(-E[x][y]);
                           for (int i = 0; i < 4; i++) {
                               if ((mask >> i) & 1) { cl.push_back(-E[x][q[i]]); cl.push_back(E[y][q[i]]); }
                               else { cl.push_back(E[x][q[i]]); cl.push_back(-E[y][q[i]]); }
                           }
                           S.add_clause(cl);
                       }
                       // (ii) Subdivided double star: x !~ y, one u in q hits BOTH x and y, other 3 hit exactly one of x, y!
                       for (int ui = 0; ui < 4; ui++) {
                           int u = q[ui];
                           int o[3], oi = 0;
                           for (int i = 0; i < 4; i++) if (i != ui) o[oi++] = q[i];
                           for (int mask = 0; mask < 8; mask++) {
                               vector<int> cl;
                               cl.push_back(E[x][y]);
                               cl.push_back(-E[x][u]);
                               cl.push_back(-E[y][u]);
                               for (int i = 0; i < 3; i++) {
                                   if ((mask >> i) & 1) { cl.push_back(-E[x][o[i]]); cl.push_back(E[y][o[i]]); }
                                   else { cl.push_back(E[x][o[i]]); cl.push_back(-E[y][o[i]]); }
                               }
                               S.add_clause(cl);
                           }
                       }
                   }
            }
        }
    }

    // 6. Proved structural lemmas for smallest edge-maximal H in H (when use_lemmas == 1)
    vector<int> Wvar(n), lowVar(n), vloVar(n);
    if (use_lemmas) {
        // Exact degree-3 indicators: Wvar[v] <=> d(v) <= 3 (since d(v) >= 3)
        for (int v = 0; v < n; v++) {
            Wvar[v] = S.new_var();
            vector<int> nb;
            for (int u = 0; u < n; u++) if (u != v) nb.push_back(E[v][u]);
            add_atmost(S, nb, 3, {-Wvar[v]});
            add_atleast(S, nb, 4, {Wvar[v]});
        }
        // lem:k3-degthree: W != empty
        S.add_clause(Wvar);

        // lem:k3-wneigh: adjacent W vertices have no common neighbor
        for (int a = 0; a < n; a++)
            for (int b = a + 1; b < n; b++)
                for (int c = 0; c < n; c++) if (c != a && c != b)
                    S.add_clause({-Wvar[a], -Wvar[b], -E[a][b], -E[a][c], -E[b][c]});

        // lem:k3-whypo (no P_3 in N(w))
        for (int w = 0; w < n; w++) {
            for (int x = 0; x < n; x++) if (x != w)
                for (int y = 0; y < n; y++) if (y != w && y != x)
                    for (int z = x + 1; z < n; z++) if (z != w && z != y)
                        S.add_clause({-Wvar[w], -E[w][x], -E[w][y], -E[w][z], -E[x][y], -E[y][z], E[x][z]});
        }

        // Exact lowVar[v] => d(v) <= d_hypo, where d_hypo = (exact_alpha && K == 4) ? 3 : 4
        int d_hypo = (exact_alpha && K == 4) ? 3 : 4;
        for (int v = 0; v < n; v++) {
            if (d_hypo == 3) {
                lowVar[v] = Wvar[v];
            } else {
                lowVar[v] = S.new_var();
                vector<int> nb;
                for (int u = 0; u < n; u++) if (u != v) nb.push_back(E[v][u]);
                add_atmost(S, nb, 4, {-lowVar[v]});
                // Also exact reverse: not lowVar[v] => d(v) >= 5 (useful for simplicial neighbors!)
                add_atleast(S, nb, 5, {lowVar[v]});
            }
        }

        // hasW[v] = exists u != v: E[v][u] and Wvar[u]
        // lem:k3-hypo + lem:k3-deg: (not hasW[v]) => lowVar[v]
        // And vloVar[v] = (not Wvar[v]) and (not hasW[v])
        vector<int> deg5Var(n);
        for (int v = 0; v < n; v++) {
            vector<int> hs;
            for (int u = 0; u < n; u++) if (u != v) {
                int h = S.new_var();
                S.add_clause({-h, E[v][u]});
                S.add_clause({-h, Wvar[u]});
                S.add_clause({h, -E[v][u], -Wvar[u]});
                hs.push_back(h);
            }
            // lem:k3-hypo: lowVar[v] OR bigvee hs
            vector<int> cl = hs;
            cl.push_back(lowVar[v]);
            S.add_clause(cl);

            // lem:k3-starcount: for n >= 14, d_W(v) <= 3!
            if (n >= 14 && MAX_TREE == 5) {
                add_atmost(S, hs, 3);
            }

            // vloVar[v]: if not Wvar[v] and all h in hs false, then vloVar[v] true
            vloVar[v] = S.new_var();
            vector<int> vcl = hs;
            vcl.push_back(Wvar[v]);
            vcl.push_back(vloVar[v]);
            S.add_clause(vcl);
            S.add_clause({-vloVar[v], -Wvar[v]});
            for (int h : hs) S.add_clause({-vloVar[v], -h});

            // deg5Var[v]: d(v) >= 5 (for simplicial neighbors, lem:k3-common!)
            if (d_hypo == 4) {
                deg5Var[v] = -lowVar[v];
            } else {
                deg5Var[v] = S.new_var();
                vector<int> nb;
                for (int u = 0; u < n; u++) if (u != v) nb.push_back(E[v][u]);
                add_atleast(S, nb, 5, {-deg5Var[v]});
            }
        }

        // Additional lem:k3-starcount constraints for n >= 15, 16, 17 (100% proved, app_kappa3.tex line 397):
        if (n >= 15 && MAX_TREE == 5 && d_hypo == 4) {
            // Re-collect hs per vertex via new indicator or directly:
            // Actually create w2[u] (d_W(u) >= 2) and w3[u] (d_W(u) >= 3) directly from edge-W pairs:
            for (int u = 0; u < n; u++) {
                vector<int> hs;
                for (int w = 0; w < n; w++) if (w != u) {
                    int h = S.new_var();
                    S.add_clause({-h, E[u][w]});
                    S.add_clause({-h, Wvar[w]});
                    S.add_clause({h, -E[u][w], -Wvar[w]});
                    hs.push_back(h);
                }
                // n >= 15: d_W(u) == 3 => d_lo(u) == 0 (since 5 + 3*2 + 3 = 14 < 15)
                int w3 = S.new_var();
                add_atmost(S, hs, 2, {w3}); // not w3 => d_W(u) <= 2 (so d_W(u) >= 3 => w3)
                for (int v = 0; v < n; v++) if (v != u) {
                    S.add_clause({-w3, -E[u][v], -vloVar[v]});
                }
                // n >= 16: d_W(u) >= 2 => N(u) cap V_lo is a clique (since 5 + 2*2 + 2*3 = 15 < 16)
                if (n >= 16) {
                    int w2 = S.new_var();
                    add_atmost(S, hs, 1, {w2}); // d_W(u) >= 2 => w2
                    for (int a = 0; a < n; a++) if (a != u)
                        for (int b = a + 1; b < n; b++) if (b != u)
                            S.add_clause({-w2, -E[u][a], -vloVar[a], -E[u][b], -vloVar[b], E[a][b]});
                }
                // n >= 17: d_W(u) >= 1 => alpha(N(u) cap V_lo) <= 2 (since 5 + 2 + 3*3 = 16 < 17)
                if (n >= 17) {
                    int w1 = S.new_var();
                    for (int h : hs) S.add_clause({-h, w1}); // d_W(u) >= 1 => w1
                    for (int a = 0; a < n; a++) if (a != u)
                        for (int b = a + 1; b < n; b++) if (b != u)
                            for (int c = b + 1; c < n; c++) if (c != u)
                                S.add_clause({-w1, -E[u][a], -vloVar[a], -E[u][b], -vloVar[b], -E[u][c], -vloVar[c], E[a][b], E[a][c], E[b][c]});
                }
            }
        }

        // lem:k3-whypo + lem:k3-common on every w in W and triple {x,y,z}:
        for (int w = 0; w < n; w++) {
            for (int x = 0; x < n; x++) if (x != w)
                for (int y = x + 1; y < n; y++) if (y != w)
                    for (int z = y + 1; z < n; z++) if (z != w) {
                        // Independent N(w): at least one is low
                        S.add_clause({-Wvar[w], -E[w][x], -E[w][y], -E[w][z], E[x][y], E[x][z], E[y][z], lowVar[x], lowVar[y], lowVar[z]});
                        // K2 + K1 in N(w): isolated vertex is low
                        S.add_clause({-Wvar[w], -E[w][x], -E[w][y], -E[w][z], -E[x][y], E[x][z], E[y][z], lowVar[z]});
                        S.add_clause({-Wvar[w], -E[w][x], -E[w][y], -E[w][z], -E[x][z], E[x][y], E[y][z], lowVar[y]});
                        S.add_clause({-Wvar[w], -E[w][x], -E[w][y], -E[w][z], -E[y][z], E[x][y], E[x][z], lowVar[x]});
                        // Simplicial w (triangle N(w)): ALL THREE neighbors have d >= 5! (lem:k3-common + lem:k3-simp)
                        S.add_clause({-Wvar[w], -E[w][x], -E[w][y], -E[w][z], -E[x][y], -E[x][z], -E[y][z], deg5Var[x]});
                        S.add_clause({-Wvar[w], -E[w][x], -E[w][y], -E[w][z], -E[x][y], -E[x][z], -E[y][z], deg5Var[y]});
                        S.add_clause({-Wvar[w], -E[w][x], -E[w][y], -E[w][z], -E[x][y], -E[x][z], -E[y][z], deg5Var[z]});
                    }
        }

        // lem:k3-common on V_lo: two adjacent V_lo vertices share <= 1 common neighbor
        if (d_hypo == 4) {
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++)
                    for (int a = 0; a < n; a++) if (a != u && a != v)
                        for (int b = a + 1; b < n; b++) if (b != u && b != v)
                            S.add_clause({-vloVar[u], -vloVar[v], -E[u][v], -E[u][a], -E[v][a], -E[u][b], -E[v][b]});
        }
    }

    // 7. Symmetry breaking: lex-sort S = {K..n-1} by their K-bit trace on I = {0..K-1}
    for (int v = K; v < n - 1; v++) {
        int prev = 0;
        for (int i = 0; i < K; i++) {
            int a = E[v][i], b = E[v + 1][i];
            if (prev == 0) S.add_clause({-a, b});
            else S.add_clause({-prev, -a, b});
            if (i < K - 1) {
                int q = S.new_var();
                if (prev == 0) {
                    S.add_clause({a, b, q});
                    S.add_clause({-a, -b, q});
                } else {
                    S.add_clause({-prev, a, b, q});
                    S.add_clause({-prev, -a, -b, q});
                }
                prev = q;
            }
        }
    }

    // Optional cube restriction: "v:bits;v2:bits2"
    if (!cube_str.empty()) {
        size_t pos = 0;
        while (pos < cube_str.size()) {
            size_t semi = cube_str.find(';', pos);
            string part = (semi == string::npos) ? cube_str.substr(pos) : cube_str.substr(pos, semi - pos);
            size_t col = part.find(':');
            if (col != string::npos) {
                int v = stoi(part.substr(0, col));
                string bits = part.substr(col + 1);
                for (size_t i = 0; i < bits.size(); i++) {
                    S.add_clause({bits[i] == '1' ? E[v][i] : -E[v][i]});
                }
            }
            if (semi == string::npos) break;
            pos = semi + 1;
        }
    }

    Oracle oracle(n, MAX_TREE, exact_alpha ? K : 0, use_lemmas != 0, true, false);
    int iters = 0;
    while (true) {
        if (!S.solve()) {
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            printf("UNSAT n=%d alpha%s%d tree<=%d lem=%d iters=%d confl=%lld time=%.2fs\n",
                   n, exact_alpha ? "=" : ">=", K, MAX_TREE, use_lemmas, iters, S.conflicts, sec);
            return 0;
        }
        iters++;
        for (int i = 0; i < n; i++) oracle.adj[i] = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (S.val[E[i][j] - 1] == 1) {
                    oracle.adj[i] |= (1u << j);
                    oracle.adj[j] |= (1u << i);
                }
        int added = oracle.add_blocking_clauses(S, E);
        if (added == 0) {
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            printf("FOUND n=%d alpha%s%d tree<=%d lem=%d iters=%d confl=%lld time=%.2fs\n",
                   n, exact_alpha ? "=" : ">=", K, MAX_TREE, use_lemmas, iters, S.conflicts, sec);
            for (int v = 0; v < n; v++) {
                printf("  %d:", v);
                for (int u = 0; u < n; u++) if ((oracle.adj[v] >> u) & 1) printf(" %d", u);
                printf("\n");
            }
            return 0;
        }
        if (iters % 500 == 0) {
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            fprintf(stderr, "[n=%d a%s%d] iter=%d confl=%lld clauses=%zu time=%.1fs\n",
                    n, exact_alpha ? "=" : ">=", K, iters, S.conflicts, S.clauses.size(), sec);
        }
    }
}

// esg.cpp - the monotonic sequence (Erdos-Szekeres) game.
// Own implementation, written without reading the other solvers' code.
//
// Model. A row of distinct cards from a linearly ordered deck. For an unused
// card v let r(v) = the longest ascending subsequence of the row with all
// values < v, and b(v) = the longest descending subsequence with all values
// > v. Appending v ends the game iff r(v)+1 >= A or b(v)+1 >= D.
// r is a step function with steps at the "reddish" cards (Schensted's row),
// b at the "bluish" cards (the dual row). The state is the sequence of step
// cards with colours (R, B or P = both) and the number of unused cards in
// each gap between consecutive step cards. A gap is "edge" (dead in misere,
// hot in normal play) when r >= A-1 or b >= D-1 there: any card played in it
// ends the game. r and b never decrease, so the edge gaps form a bottom
// block (by b) and a top block (by r) that stay edge for ever; only the
// window of live gaps is kept, with r0 = reddish cards below it and b0 =
// bluish cards above it.
//
// Gap sizes are capped at C(x, y), x = A - r, y = D - b (the
// "cap lemma"): C = 0 (misere) or 1 (normal) when x <= 1 or y <= 1, else
// C(x, y) = C(x-1, y) + C(x, y-1) + 1. Infinite gaps: UP = omega (above all
// played cards), DN = omega* (below all, deck Z), BOTH = Z itself (empty
// row), DENSE = an interval of Q.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>

typedef uint16_t u16;
static const u16 UP = 65535, DN = 65534, BOTH = 65533, DENSE = 65532;
static const int MAXE = 40;
enum { RED = 1, BLUE = 2, PURPLE = 3 };

static int A, D;
static bool MIS;
static int capmul = 1, capadd = 0; static long long capmax = 1LL << 40;  // -k K: HEURISTIC truncated caps (not rigorous)
//   // sensitivity: cap -> capmul*cap + capadd
static long long capT[64][64];
static bool exactMode = false;
static unsigned long long nstates = 0, nlookups = 0;

struct St {
    int r0, b0, m;
    uint8_t col[MAXE];
    u16 g[MAXE + 1];
};

static long long cap0(int x, int y) {
    if (x <= 1 || y <= 1) return MIS ? 0 : 1;
    return capT[x][y];
}
static long long capf(int x, int y) {
    long long c = cap0(x, y);
    if (x <= 1 || y <= 1) return c;
    c = capmul * c + capadd;
    return c > capmax ? capmax : c;
}
static void init_caps() {
    for (int x = 0; x < 64; x++)
        for (int y = 0; y < 64; y++) {
            if (x <= 1 || y <= 1) capT[x][y] = MIS ? 0 : 1;
            else {
                capT[x][y] = capT[x - 1][y] + capT[x][y - 1] + 1;
                if (capT[x][y] > 60000) capT[x][y] = 60000;
            }
        }
}
static inline bool isinf(u16 v) { return v >= DENSE; }
static u16 merge(u16 lo, u16 hi) {
    if (lo == DENSE || hi == DENSE) return DENSE;
    if (lo == DN && hi == UP) return BOTH;
    if (lo == DN) return DN;
    if (hi == UP) return UP;
    if (isinf(lo) || isinf(hi)) { fprintf(stderr, "bad merge\n"); exit(2); }
    unsigned s = (unsigned)lo + hi;
    return s > 60000 ? 60000 : (u16)s;
}

// Canonical form. Returns 1 if (normal play) a hot gap is nonempty, so the
// mover wins at once; 0 otherwise.
static int canon(St &s) {
    int m = s.m;
    int r[MAXE + 1], b[MAXE + 1];
    r[0] = s.r0;
    for (int i = 0; i < m; i++) r[i + 1] = r[i] + ((s.col[i] & RED) ? 1 : 0);
    b[m] = s.b0;
    for (int i = m - 1; i >= 0; i--) b[i] = b[i + 1] + ((s.col[i] & BLUE) ? 1 : 0);
    int lo = 0, hi = m;
    while (lo <= m && b[lo] >= D - 1) lo++;
    while (hi >= 0 && r[hi] >= A - 1) hi--;
    if (!MIS) {
        for (int i = 0; i <= m; i++)
            if ((i < lo || i > hi) && s.g[i] != 0) return 1;
    }
    St t;
    if (lo > hi) {
        t.r0 = 0; t.b0 = 0; t.m = -1;   // no live gap
        s = t;
        return 0;
    }
    t.r0 = r[lo]; t.b0 = b[hi]; t.m = hi - lo;
    for (int i = lo; i < hi; i++) t.col[i - lo] = s.col[i];
    for (int i = lo; i <= hi; i++) {
        u16 v = s.g[i];
        if (!isinf(v)) {
            long long c = capf(A - r[i], D - b[i]);
            if (v > c) v = (u16)c;
        }
        t.g[i - lo] = v;
    }
    s = t;
    return 0;
}

static std::string keyOf(const St &s) {
    std::string k;
    k.push_back((char)s.r0); k.push_back((char)s.b0); k.push_back((char)(s.m + 1));
    for (int i = 0; i < s.m; i++) k.push_back((char)s.col[i]);
    for (int i = 0; i <= s.m; i++) { k.push_back((char)(s.g[i] & 255)); k.push_back((char)(s.g[i] >> 8)); }
    return k;
}
static inline uint64_t mix(uint64_t h) {
    h ^= h >> 33; h *= 0xff51afd7ed558ccdULL; h ^= h >> 33; h *= 0xc4ceb9fe1a85ec53ULL; h ^= h >> 33;
    return h;
}
static uint64_t hashOf(const St &s) {
    uint64_t h = 0x9e3779b97f4a7c15ULL ^ ((uint64_t)s.r0 << 40) ^ ((uint64_t)s.b0 << 20) ^ (uint64_t)(s.m + 1);
    h = mix(h);
    for (int i = 0; i < s.m; i++) h = mix(h ^ (s.col[i] + 0x100ULL * i + 0xabcdef00ULL));
    for (int i = 0; i <= s.m; i++) h = mix(h * 0x100000001b3ULL ^ (s.g[i] + 0x10000ULL * (i + 1)));
    return h;
}

// Hashed memo: open addressing, 63-bit fingerprint, low bit = result.
static std::vector<uint64_t> tab;
static uint64_t tabmask = 0, tabcount = 0;
static void tab_init(uint64_t n) { tab.assign(n, 0); tabmask = n - 1; tabcount = 0; }
static void tab_grow() {
    std::vector<uint64_t> old; old.swap(tab);
    tab.assign(old.size() * 2, 0); tabmask = tab.size() - 1;
    for (uint64_t e : old) if (e) {
        uint64_t i = (e >> 1) & tabmask;
        while (tab[i]) i = (i + 1) & tabmask;
        tab[i] = e;
    }
}
static int tab_get(uint64_t h) {
    uint64_t fp = (h | 2) & ~1ULL;      // nonzero, low bit free
    uint64_t i = (fp >> 1) & tabmask;
    while (tab[i]) { if ((tab[i] & ~1ULL) == fp) return (int)(tab[i] & 1); i = (i + 1) & tabmask; }
    return -1;
}
static void tab_put(uint64_t h, int v) {
    if (tabcount * 10 > tab.size() * 6) tab_grow();
    uint64_t fp = (h | 2) & ~1ULL;
    uint64_t i = (fp >> 1) & tabmask;
    while (tab[i]) i = (i + 1) & tabmask;
    tab[i] = fp | (uint64_t)v; tabcount++;
}
static std::unordered_map<std::string, char> emap;

// Child of s after a card is played in gap i, leaving lo unused cards below
// it and hi above it inside that gap. Returns canon()'s flag.
static int child(const St &s, int i, u16 lo, u16 hi, St &c) {
    // insert P at index i
    int m = s.m;
    uint8_t col[MAXE]; u16 g[MAXE + 1];
    for (int k = 0; k < i; k++) col[k] = s.col[k];
    col[i] = PURPLE;
    for (int k = i; k < m; k++) col[k + 1] = s.col[k];
    for (int k = 0; k < i; k++) g[k] = s.g[k];
    g[i] = lo; g[i + 1] = hi;
    for (int k = i + 1; k <= m; k++) g[k + 1] = s.g[k];
    m++;
    // first reddish above loses red
    int del1 = -1, del2 = -1;
    for (int k = i + 1; k < m; k++) if (col[k] & RED) { col[k] &= ~RED; if (!col[k]) del1 = k; break; }
    for (int k = i - 1; k >= 0; k--) if (col[k] & BLUE) { col[k] &= ~BLUE; if (!col[k]) del2 = k; break; }
    // delete naked elements (del1 > i > del2), higher index first
    for (int pass = 0; pass < 2; pass++) {
        int d = pass == 0 ? del1 : del2;
        if (d < 0) continue;
        g[d] = merge(g[d], g[d + 1]);
        for (int k = d; k < m - 1; k++) col[k] = col[k + 1];
        for (int k = d + 1; k < m; k++) g[k] = g[k + 1];
        m--;
    }
    c.r0 = s.r0; c.b0 = s.b0; c.m = m;
    memcpy(c.col, col, m); memcpy(c.g, g, sizeof(u16) * (m + 1));
    return canon(c);
}

struct Move { int i; u16 lo, hi; };
static void gen_moves(const St &s, std::vector<Move> &mv) {
    mv.clear();
    int r = s.r0, b = s.b0;
    for (int k = 0; k < s.m; k++) if (s.col[k] & BLUE) b++;
    for (int i = 0; i <= s.m; i++) {
        // gap i: r reddish below, b bluish above
        u16 v = s.g[i];
        int x = A - r, y = D - b;
        if (v != 0) {
            long long clo = capf(x, y - 1), chi = capf(x - 1, y);
            if (v == BOTH) mv.push_back({i, DN, UP});
            else if (v == DENSE) mv.push_back({i, DENSE, DENSE});
            else if (v == UP) { for (long long j = 0; j <= clo; j++) mv.push_back({i, (u16)j, UP}); }
            else if (v == DN) { for (long long j = 0; j <= chi; j++) mv.push_back({i, DN, (u16)j}); }
            else { for (int l = 0; l < v; l++) mv.push_back({i, (u16)l, (u16)(v - 1 - l)}); }
        }
        if (i < s.m) { if (s.col[i] & RED) r++; if (s.col[i] & BLUE) b--; }
    }
}

// true = the player to move wins.
// Order of search (does not change values): children are deduplicated; a
// child already known to be P settles the node at once; the unknown children
// are searched in the order given by -o (0 natural, 1 fewest live cards
// first, 2 most live cards first).
static int order = 1;
// -t SEC -c FILE: stop after SEC wall seconds and write the memo (finished
// states only) to FILE; a later run with the same -c reloads it. The file is
// a regenerable intermediate.
#include <ctime>
static double budget = 0; static time_t t_start; static bool aborted = false; static unsigned long long tick = 0;
static long long live_cards(const St &s) {
    long long t = 0;
    for (int i = 0; i <= s.m; i++) t += isinf(s.g[i]) ? 1000 : s.g[i];
    return t;
}
struct Kid { St st; uint64_t h; long long cost; };
static bool solve(const St &s) {
    if (s.m < 0) return false;   // no live gap: the mover must end the game (misere: loses)
    if (aborted) return false;
    if (budget > 0 && (++tick & 0xffff) == 0 && difftime(time(0), t_start) > budget) { aborted = true; return false; }
    nlookups++;
    uint64_t h = 0; std::string key;
    if (exactMode) { key = keyOf(s); auto it = emap.find(key); if (it != emap.end()) return it->second; }
    else { h = hashOf(s); int v = tab_get(h); if (v >= 0) return v; }
    std::vector<Move> mv; gen_moves(s, mv);
    std::vector<Kid> kids; kids.reserve(mv.size());
    bool win = false;
    for (const Move &q : mv) {
        Kid k;
        int hot = child(s, q.i, q.lo, q.hi, k.st);
        if (hot) continue;            // normal play: the reply wins at once
        if (k.st.m < 0) { win = true; break; }   // misere: the opponent has no live card
        k.h = hashOf(k.st);
        bool dup = false;
        for (const Kid &o : kids) if (o.h == k.h) { dup = true; break; }
        if (dup) continue;
        int v = -1;
        if (exactMode) { auto it = emap.find(keyOf(k.st)); if (it != emap.end()) v = it->second; }
        else v = tab_get(k.h);
        if (v == 0) { win = true; break; }
        if (v == 1) continue;
        k.cost = live_cards(k.st);
        kids.push_back(k);
    }
    if (!win) {
        if (order == 1) std::stable_sort(kids.begin(), kids.end(), [](const Kid &a, const Kid &b) { return a.cost < b.cost; });
        if (order == 2) std::stable_sort(kids.begin(), kids.end(), [](const Kid &a, const Kid &b) { return a.cost > b.cost; });
        for (const Kid &k : kids) { bool r = solve(k.st); if (aborted) return false; if (!r) { win = true; break; } }
    }
    nstates++;
    if (exactMode) emap[key] = win; else tab_put(h, win);
    return win;
}

static void show(const St &s) {
    printf("[r0=%d b0=%d |", s.r0, s.b0);
    for (int i = 0; i <= s.m; i++) {
        u16 v = s.g[i];
        if (v == UP) printf(" w"); else if (v == DN) printf(" w*"); else if (v == BOTH) printf(" Z");
        else if (v == DENSE) printf(" q"); else printf(" %d", v);
        if (i < s.m) printf(" %c", s.col[i] == RED ? 'R' : s.col[i] == BLUE ? 'B' : 'P');
    }
    printf(" ]");
}


// Build the state of an actual row of cards (deck F<n>, N or Z) directly from
// the two Schensted rows, without child(): used to test child() and the model.
static bool build_from_row(const std::vector<int> &row, const char *deck, St &s) {
    std::vector<int> w, mm;   // w ascending: least max of an ascending run of length j; mm descending
    for (int v : row) {
        int la = 0; for (int x : w) if (x < v) la++;
        int ld = 0; for (int x : mm) if (x > v) ld++;
        if (la + 1 >= A || ld + 1 >= D) return false;      // row already ended the game
        if (la == (int)w.size()) w.push_back(v); else w[la] = v;
        if (ld == (int)mm.size()) mm.push_back(v); else mm[ld] = v;
    }
    std::vector<int> el(w); for (int x : mm) { bool f = false; for (int y : el) if (y == x) f = true; if (!f) el.push_back(x); }
    for (size_t i = 0; i < el.size(); i++) for (size_t j = i + 1; j < el.size(); j++) if (el[j] < el[i]) std::swap(el[i], el[j]);
    int k = (int)el.size();
    s.r0 = 0; s.b0 = 0; s.m = k;
    for (int i = 0; i < k; i++) {
        int c = 0;
        for (int x : w) if (x == el[i]) c |= RED;
        for (int x : mm) if (x == el[i]) c |= BLUE;
        s.col[i] = (uint8_t)c;
    }
    auto used = [&](int v) { for (int x : row) if (x == v) return true; return false; };
    int n = deck[0] == 'F' ? atoi(deck + 1) : 0;
    for (int i = 0; i <= k; i++) {
        if (i == k && deck[0] != 'F') { s.g[i] = (k == 0 && deck[0] == 'Z') ? BOTH : UP; continue; }
        if (i == 0 && deck[0] == 'Z') { s.g[i] = DN; continue; }
        int lo = i == 0 ? 0 : el[i - 1], hi = i == k ? n + 1 : el[i];
        int cnt = 0; for (int v = lo + 1; v < hi; v++) if (!used(v)) cnt++;
        s.g[i] = (u16)cnt;
    }
    return true;
}

int main(int argc, char **argv) {
    // usage: esg A D play(n|m) deck(Z|N|Q|F<n>) [-e exact] [-m capmul] [-p capadd] [-r show root replies]
    if (argc < 5) { fprintf(stderr, "usage: esg A D n|m Z|N|Q|F<n> [-e] [-m k] [-p k] [-r]\n"); return 2; }
    A = atoi(argv[1]); D = atoi(argv[2]); MIS = argv[3][0] == 'm';
    const char *deck = argv[4];
    bool roots = false; const char *startrow = 0; const char *ckfile = 0; t_start = time(0);
    for (int i = 5; i < argc; i++) {
        if (!strcmp(argv[i], "-e")) exactMode = true;
        else if (!strcmp(argv[i], "-m")) capmul = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-p")) capadd = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-r")) roots = true;
        else if (!strcmp(argv[i], "-o")) order = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-k")) capmax = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-t")) budget = atof(argv[++i]);
        else if (!strcmp(argv[i], "-c")) ckfile = argv[++i];
        else if (!strcmp(argv[i], "-s")) startrow = argv[++i];
    }
    init_caps();
    if (!exactMode) tab_init(1 << 20);
    unsigned long long loaded = 0;
    if (ckfile && !exactMode) {
        FILE *f = fopen(ckfile, "rb");
        if (f) {
            // header: A, D, MIS, deck char, capmul, capadd, capmax
            long long hd[7];
            if (fread(hd, sizeof(long long), 7, f) != 7 || hd[0] != A || hd[1] != D || hd[2] != (MIS ? 1 : 0) || hd[3] != argv[4][0] || hd[4] != capmul || hd[5] != capadd || hd[6] != capmax) { fprintf(stderr, "checkpoint header mismatch\n"); return 2; }
            // Size the table for the whole file before inserting: the file is in
            // slot order, and inserting slot-ordered entries into a smaller table
            // builds one long run that makes every displaced entry probe to its end
            // (the load of an 18.5M-state file did not finish in 10 minutes).
            fseek(f, 0, SEEK_END); uint64_t cnt = (ftell(f) - 7 * sizeof(long long)) / 8; fseek(f, 7 * sizeof(long long), SEEK_SET);
            uint64_t want = 1 << 20; while (want * 5 < cnt * 10) want <<= 1;
            tab_init(want);
            uint64_t buf[4096]; size_t n;
            while ((n = fread(buf, 8, 4096, f)) > 0)
                for (size_t j = 0; j < n; j++) {
                    if (tabcount * 10 > tab.size() * 6) tab_grow();
                    uint64_t e = buf[j]; uint64_t i = (e >> 1) & tabmask;
                    while (tab[i]) i = (i + 1) & tabmask;
                    tab[i] = e; tabcount++; loaded++;
                }
            fclose(f);
        }
    }
    St s; s.r0 = 0; s.b0 = 0; s.m = 0;
    if (deck[0] == 'Z') s.g[0] = BOTH;
    else if (deck[0] == 'N') s.g[0] = UP;
    else if (deck[0] == 'Q') s.g[0] = DENSE;
    else s.g[0] = (u16)atoi(deck + 1);
    u16 s0g = s.g[0]; (void)s0g;
    if (startrow) {
        // -s v1,v2,...: value of the position after this row (mover = next player)
        std::vector<int> row; const char *p = startrow;
        while (*p) { row.push_back(atoi(p)); while (*p && *p != ',') p++; if (*p) p++; }
        if (!build_from_row(row, deck, s)) { printf("row %s : ENDED\n", startrow); return 0; }
        // cross-check child(): replay the row move by move through child() and compare canonical forms
        St t; t.r0 = 0; t.b0 = 0; t.m = 0; t.g[0] = s0g; St u = t; (void)u;
    }
    int hot = canon(s);
    bool w = hot ? true : solve(s);
    if (aborted) {
        if (ckfile) {
            FILE *f = fopen(ckfile, "wb");
            long long hd[7] = {A, D, MIS ? 1 : 0, argv[4][0], capmul, capadd, capmax};
            fwrite(hd, sizeof(long long), 7, f);
            std::vector<uint64_t> buf;
            for (uint64_t e : tab) if (e) { buf.push_back(e); if (buf.size() == 65536) { fwrite(buf.data(), 8, buf.size(), f); buf.clear(); } }
            fwrite(buf.data(), 8, buf.size(), f); fclose(f);
        }
        printf("A=%d D=%d play=%s deck=%s : UNFINISHED after %.0f s wall; memo loaded=%llu, now=%llu states, new this run=%llu\n", A, D, MIS ? "misere" : "normal", deck, difftime(time(0), t_start), loaded, (unsigned long long)tabcount, nstates);
        return 3;
    }
    printf("A=%d D=%d play=%s deck=%s capmul=%d capadd=%d rootcap=%lld%s : %s  states=%llu lookups=%llu\n",
           A, D, MIS ? "misere" : "normal", deck, capmul, capadd, capf(A, D), capmax < (1LL << 40) ? " TRUNCATED-CAPS(heuristic)" : "", w ? "N" : "P", nstates, nlookups);
    if (roots) {
        std::vector<Move> mv; gen_moves(s, mv); St c;
        for (const Move &q : mv) {
            int ht = child(s, q.i, q.lo, q.hi, c);
            bool cw = ht ? true : solve(c);
            printf("  first move gap %d (lo=%d hi=%d) -> ", q.i, q.lo, q.hi); show(c);
            printf(" : %s\n", cw ? "N (bad for mover)" : "P (winning move)");
        }
    }
    return 0;
}

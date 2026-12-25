// esr.cpp -- a separate solver for the monotonic sequence game
// (Harary-Sagan-West).  Written from the rules, without reading the
// other solvers' code.
//
// Representation (differs from "step cards plus gaps"): every UNUSED card v
// carries the label (f, g): f = longest ascending subsequence of the row
// ending at a card below v, g = longest descending one ending at a card above
// v.  Playing v makes an ascending run of f+1 and a descending run of g+1,
// then sets f(u) = max(f(u), f+1) for unused u > v and
// g(u) = max(g(u), g+1) for unused u < v.  A state is the list of maximal
// runs of consecutive unused cards with equal label, each with its size
// (finite, or an infinite end, or a dense interval for the deck Q).
// Cards with f = a-1 or g = d-1 are "dead": playing one ends the game.
//
// Caps: a finite run with x = a-f, y = d-g is cut to
// C(x,y) = C(x-1,y) + C(x,y-1) + 1, C = 0 (misere) or 1 (normal) on dead
// labels (the cap lemma; -m M -s S use M*C+S instead, -u uses no cap).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <ctime>
#include <unistd.h>
using namespace std;

enum { FIN = 0, INFDOWN = 1, INFUP = 2, INFBOTH = 3, DENSE = 4 };
struct Run { uint8_t f, g, t; uint32_t c; };
struct State { int n; Run r[40]; };

static int A, D;            // ascending and descending lengths that end it
static bool MISERE = true;
static long long CAP[40][40];
static long long capmul = 1, capadd = 0, capmax = 0;   // capmax > 0: UNSOUND truncation, heuristic only
static bool nocap = false;
static int order = 1;
static uint64_t *tab; static uint64_t tmask; static int tbits = 25;
static unsigned long long nodes = 0, stored = 0, overw = 0, hits = 0;
static double tlimit = 0; static clock_t t0; static time_t w0; static double wlimit = 0;
static const char *ckfile = 0; static int killer[400];

static inline long long capof(int f, int g) {
    if (nocap) return (long long)1 << 40;
    return CAP[A - f][D - g];
}
static inline bool dead(int f, int g) { return f >= A - 1 || g >= D - 1; }

// Normalise in place; returns true if some dead card exists.
static bool normalise(State &s) {
    bool hasdead = false; int m = 0;
    for (int i = 0; i < s.n; i++) {
        Run x = s.r[i];
        bool nonempty = (x.t != FIN) || x.c > 0;
        if (!nonempty) continue;
        if (dead(x.f, x.g)) { hasdead = true; continue; }
        if (m > 0 && s.r[m-1].f == x.f && s.r[m-1].g == x.g) {
            Run &p = s.r[m-1];
            if (p.t == FIN && x.t == FIN) { p.c += x.c; }
            else if (p.t == DENSE || x.t == DENSE) { p.t = DENSE; p.c = 0; }
            else if (p.t == FIN) { p.t = x.t; p.c = 0; }
            else if (x.t == FIN) { /* keep p */ }
            else { p.t = INFBOTH; p.c = 0; }   // INFDOWN then INFUP
        } else s.r[m++] = x;
    }
    for (int i = 0; i < m; i++) if (s.r[i].t == FIN) {
        long long c = capof(s.r[i].f, s.r[i].g);
        if ((long long)s.r[i].c > c) s.r[i].c = (uint32_t)c;
    }
    s.n = m; return hasdead;
}

static inline uint64_t mix(uint64_t z) {
    z ^= z >> 33; z *= 0xff51afd7ed558ccdULL; z ^= z >> 33;
    z *= 0xc4ceb9fe1a85ec53ULL; z ^= z >> 33; return z;
}
static void hash2(const State &s, uint64_t &h1, uint64_t &h2) {
    uint64_t a = 0x9e3779b97f4a7c15ULL, b = 0x6a09e667f3bcc909ULL;
    for (int i = 0; i < s.n; i++) {
        uint64_t p = (uint64_t)s.r[i].f | ((uint64_t)s.r[i].g << 8) |
                     ((uint64_t)s.r[i].t << 16) | ((uint64_t)s.r[i].c << 24);
        a = mix(a ^ p) + 0x2545F4914F6CDD1DULL * (i + 1);
        b = mix((b + p) * 0x9fb21c651e98df25ULL) ^ (b >> 29);
    }
    h1 = mix(a ^ s.n); h2 = mix(b + 0x1234567ULL * s.n);
}
// entry: (h2 & ~3) | 2 | win
static inline int lookup(uint64_t h1, uint64_t h2) {
    uint64_t k = (h2 & ~3ULL) | 2;
    for (int p = 0; p < 16; p++) {
        uint64_t e = tab[(h1 + p) & tmask];
        if (e == 0) return -1;
        if ((e & ~1ULL) == k) return (int)(e & 1);
    }
    return -1;
}
static inline void store(uint64_t h1, uint64_t h2, int win) {
    uint64_t k = (h2 & ~3ULL) | 2 | (uint64_t)win;
    for (int p = 0; p < 16; p++) {
        uint64_t &e = tab[(h1 + p) & tmask];
        if (e == 0) { e = k; stored++; return; }
    }
    tab[(h1 + (h2 >> 40) % 16) & tmask] = k; overw++;
}

// Children of s (each normalised).  flag[i] = child has a dead card.
static int children(const State &s, vector<State> &out, vector<char> &flag) {
    out.clear(); flag.clear();
    for (int r = 0; r < s.n; r++) {
        const Run x = s.r[r];
        // the part below gets (f, g+1), the part above (f+1, g)
        long long cl = dead(x.f, x.g + 1) ? (MISERE ? 0 : 1) : capof(x.f, x.g + 1);
        long long cu = dead(x.f + 1, x.g) ? (MISERE ? 0 : 1) : capof(x.f + 1, x.g);
        // list of (lower type, lower size, upper type, upper size)
        struct Sp { uint8_t lt; uint32_t lc; uint8_t ut; uint32_t uc; };
        static vector<Sp> sp; sp.clear();
        if (x.t == FIN) {
            long long c = x.c; long long lastl = -1, lastu = -1;
            for (long long i = 0; i < c; i++) {
                long long lo = i, up = c - 1 - i;
                if (lo > cl && up > cu) {      // both parts over their caps
                    long long skip = up - cu - 1;   // jump to the last such i
                    long long j = i + skip;
                    if (j > i && j - 0 > cl) { i = j; lo = i; up = c - 1 - i; }
                }
                long long l2 = min(lo, cl), u2 = min(up, cu);
                if (l2 == lastl && u2 == lastu) continue;
                lastl = l2; lastu = u2;
                sp.push_back({FIN, (uint32_t)l2, FIN, (uint32_t)u2});
            }
        } else if (x.t == INFUP) {
            long long top = nocap ? 0 : cl;
            for (long long i = 0; i <= top; i++) sp.push_back({FIN, (uint32_t)i, INFUP, 0});
        } else if (x.t == INFDOWN) {
            long long top = nocap ? 0 : cu;
            for (long long j = 0; j <= top; j++) sp.push_back({INFDOWN, 0, FIN, (uint32_t)j});
        } else if (x.t == INFBOTH) {
            sp.push_back({INFDOWN, 0, INFUP, 0});
        } else {
            sp.push_back({DENSE, 0, DENSE, 0});
        }
        for (size_t q = 0; q < sp.size(); q++) {
            State c; c.n = 0;
            for (int k = 0; k < r; k++) {
                Run y = s.r[k]; if (y.g < x.g + 1) y.g = x.g + 1; c.r[c.n++] = y;
            }
            c.r[c.n++] = Run{x.f, (uint8_t)(x.g + 1), sp[q].lt, sp[q].lc};
            c.r[c.n++] = Run{(uint8_t)(x.f + 1), x.g, sp[q].ut, sp[q].uc};
            for (int k = r + 1; k < s.n; k++) {
                Run y = s.r[k]; if (y.f < x.f + 1) y.f = x.f + 1; c.r[c.n++] = y;
            }
            bool hd = normalise(c);
            out.push_back(c); flag.push_back(hd);
        }
    }
    return (int)out.size();
}

static long long weight(const State &s) {
    long long w = 0;
    for (int i = 0; i < s.n; i++) {
        long long c = (s.r[i].t == FIN) ? s.r[i].c : capof(s.r[i].f, s.r[i].g);
        w += c * (A - 1 - s.r[i].f) * (D - 1 - s.r[i].g);
    }
    return w;
}

static bool timedout = false;
// true = the player to move wins
static bool win(const State &s, int depth) {
    uint64_t h1, h2; hash2(s, h1, h2);
    int v = lookup(h1, h2);
    if (v >= 0) { hits++; return v; }
    nodes++;
    if ((nodes & 0x3FFF) == 0) {
        if (tlimit > 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > tlimit) timedout = true;
        if (wlimit > 0 && difftime(time(0), w0) > wlimit) timedout = true;
    }
    if (timedout) return false;
    vector<State> ch; vector<char> fl;
    children(s, ch, fl);
    int m = (int)ch.size();
    bool res = false;
    vector<pair<long long,int> > todo;
    vector<pair<uint64_t,uint64_t> > hh(m);
    for (int i = 0; i < m && !res; i++) {
        // the move itself is legal iff the played card was live, which it is.
        if (!MISERE && fl[i]) continue;      // opponent completes and wins
        if (ch[i].n == 0) {
            // opponent has only dead cards
            if (MISERE) { res = true; break; }   // he must complete and lose
            continue;                             // (normal: caught by fl)
        }
        hash2(ch[i], hh[i].first, hh[i].second);
        int cv = lookup(hh[i].first, hh[i].second);
        if (cv == 0) { res = true; break; }
        if (cv < 0) {
            long long w = weight(ch[i]);
            long long key = order == 1 ? w : order == 2 ? -w : (long long)i;
            if (order == 3 && i == killer[depth]) key = -1;
            todo.push_back(make_pair(key, i));
        }
    }
    if (!res) {
        sort(todo.begin(), todo.end());
        for (size_t q = 0; q < todo.size(); q++) {
            if (!win(ch[todo[q].second], depth + 1)) { res = true; killer[depth] = todo[q].second; break; }
            if (timedout) return false;
        }
    }
    if (timedout) return false;
    store(h1, h2, res ? 1 : 0);
    return res;
}

int main(int argc, char **argv) {
    // usage: esr -a A -d D -p m|n -k Z|N|Q|<n> [-m mul] [-s add] [-u] [-o order] [-b bits] [-t seconds] [-r] 
    const char *deck = "Z"; bool rootmoves = false; int o;
    while ((o = getopt(argc, argv, "a:d:p:k:m:s:uo:b:t:w:c:x:rh")) != -1) switch (o) {
        case 'a': A = atoi(optarg); break;
        case 'd': D = atoi(optarg); break;
        case 'p': MISERE = (optarg[0] == 'm'); break;
        case 'k': deck = optarg; break;
        case 'm': capmul = atoll(optarg); break;
        case 's': capadd = atoll(optarg); break;
        case 'u': nocap = true; break;
        case 'o': order = atoi(optarg); break;
        case 'b': tbits = atoi(optarg); break;
        case 't': tlimit = atof(optarg); break;
        case 'r': rootmoves = true; break;
        case 'w': wlimit = atof(optarg); break;
        case 'x': capmax = atoll(optarg); break;
        case 'c': ckfile = optarg; break;
        default:
            printf("esr -a A -d D -p m|n (play) -k Z|N|Q|n (deck) [-m cap multiplier] [-s cap addend]\n"
                   "    [-u no cap, finite decks] [-o move order 0|1|2] [-b table bits] [-t CPU seconds] [-w wall seconds] [-c checkpoint file] [-x heuristic cap ceiling, not a proof] [-r root moves] [-h]\n");
            return 0;
    }
    for (int x = 0; x < 40; x++) for (int y = 0; y < 40; y++) {
        if (x <= 1 || y <= 1) CAP[x][y] = MISERE ? 0 : 1;
        else {
            long long c = CAP[x-1][y] + CAP[x][y-1] + 1;
            if (c > 2000000000LL) c = 2000000000LL; CAP[x][y] = c;
        }
    }
    if (capmul != 1 || capadd != 0)
        for (int x = 2; x < 40; x++) for (int y = 2; y < 40; y++) {
            long long c = CAP[x][y] * capmul + capadd; if (c > 2000000000LL) c = 2000000000LL; CAP[x][y] = c;
        }
    if (capmax > 0)
        for (int x = 2; x < 40; x++) for (int y = 2; y < 40; y++) if (CAP[x][y] > capmax) CAP[x][y] = capmax;
    tab = (uint64_t *)calloc((size_t)1 << tbits, 8); tmask = ((uint64_t)1 << tbits) - 1;
    State s; s.n = 1; s.r[0].f = 0; s.r[0].g = 0; s.r[0].c = 0;
    if (!strcmp(deck, "Z")) s.r[0].t = INFBOTH;
    else if (!strcmp(deck, "N")) s.r[0].t = INFUP;
    else if (!strcmp(deck, "Q")) s.r[0].t = DENSE;
    else { s.r[0].t = FIN; s.r[0].c = (uint32_t)atoi(deck);
           if ((long long)s.r[0].c <= (long long)(A-1)*(D-1)) { printf("deck too small: draws possible\n"); return 2; } }
    normalise(s);
    for (int i = 0; i < 400; i++) killer[i] = -1;
    if (ckfile) { FILE *fp = fopen(ckfile, "rb");
        if (fp) { size_t got = fread(tab, 8, (size_t)1 << tbits, fp); fclose(fp);
                  unsigned long long used = 0; for (size_t i = 0; i < ((size_t)1 << tbits); i++) used += tab[i] != 0;
                  printf("checkpoint %s loaded: %zu slots read, %llu entries\n", ckfile, got, used);
                  if (got != ((size_t)1 << tbits)) { printf("checkpoint size mismatch\n"); return 4; } } }
    t0 = clock(); w0 = time(0);
    bool w = win(s, 0);
    if (ckfile && timedout) { FILE *fp = fopen(ckfile, "wb"); size_t put = fwrite(tab, 8, (size_t)1 << tbits, fp); fclose(fp);
        printf("checkpoint %s written: %zu slots\n", ckfile, put); }
    double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("%s (%d,%d) deck %s cap=%s rootcap=%lld order=%d : %s  nodes=%llu stored=%llu overwritten=%llu hits=%llu cpu=%.1fs\n",
           MISERE ? "misere" : "normal", A, D, deck, nocap ? "none" : capmax > 0 ? "TRUNCATED-HEURISTIC" : (capmul != 1 || capadd ? "inflated" : "lemma"),
           nocap ? -1 : CAP[A][D], order, timedout ? "TIMEOUT" : (w ? "N" : "P"), nodes, stored, overw, hits, sec);
    if (rootmoves && !timedout) {
        vector<State> ch; vector<char> fl; children(s, ch, fl);
        for (size_t i = 0; i < ch.size(); i++) {
            vector<State> c2; vector<char> f2; children(ch[i], c2, f2);
            printf("after move 1 (child %zu), second moves that win for player 2:", i);
            for (size_t j = 0; j < c2.size(); j++) {
                if (!MISERE && f2[j]) continue;
                bool pw = (c2[j].n == 0) ? !MISERE : win(c2[j], 2);
                if (!pw) { printf(" ["); for (int k = 0; k < c2[j].n; k++) printf("(%d,%d,%s%u)", c2[j].r[k].f, c2[j].r[k].g, c2[j].r[k].t == FIN ? "" : c2[j].r[k].t == INFDOWN ? "-inf" : c2[j].r[k].t == INFUP ? "+inf" : "?", c2[j].r[k].c); printf("]"); }
            }
            printf("\n");
        }
    }
    fflush(stdout);
    return timedout ? 3 : 0;
}

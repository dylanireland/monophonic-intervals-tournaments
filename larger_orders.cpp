// The numbers for shortest paths in Section 8 of the paper "Strong tournaments split into two monophonic interval sets, and
// hull sets of bipartite tournaments", for lists of tournaments made with the package nauty. The program also counts the
// tournaments with two disjoint interval sets, which is a test of Theorem 1.
//
//   c++ -O3 -std=c++11 -o larger_orders larger_orders.cpp
//   gentourng -c -q 9 | ./larger_orders 9
//
// gentourng writes one tournament per line, the upper triangle of its matrix row by row with 1 for an arc i -> j, i < j.
// For n = 10 the list has 9355949 lines. It can be split into four parts with "gentourng -c -q 10 0/4" to "3/4".
//
// The program prints how many tournaments have interval number 2, 3, ..., how many have two disjoint interval sets that
// together contain all vertices, and the same count of least sets if only shortest paths are allowed.
// Sets of vertices are numbers: the bit v stands for the vertex v.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

typedef uint32_t Set;
static int n;
static Set all, out[12], into[12];              // out[u]: all v with u -> v, into[v]: all u with u -> v
static Set minimal[12][12], shortest[12][12];   // vertices on such paths between u and w, in either direction

static void add(Set table[12][12], int u, int w, Set vertices) {
  table[u][w] |= vertices;
  table[w][u] |= vertices;
}

// The path goes from first to last. The set allowed contains the vertices with arcs to all its vertices except last.
static void longer(int first, int last, Set path, Set allowed) {
  for (Set next = out[last] & allowed & ~path; next; next &= next - 1) {
    int v = __builtin_ctz(next);
    add(minimal, first, v, path | 1u << v);
    longer(first, v, path | 1u << v, allowed & into[last]);
  }
}

static bool shortest_paths() {                  // false if the tournament is not strong
  std::vector<std::vector<int> > distance(n, std::vector<int>(n, 0));
  for (int u = 0; u < n; u++) {
    Set seen = 1u << u;
    for (int d = 1; seen != all; d++) {
      Set layer = 0;
      for (int v = 0; v < n; v++) if (seen >> v & 1) layer |= out[v];
      layer &= ~seen;
      if (!layer) return false;
      for (int v = 0; v < n; v++) if (layer >> v & 1) distance[u][v] = d;
      seen |= layer;
    }
  }
  for (int u = 0; u < n; u++)
    for (int w = 0; w < n; w++)
      for (int v = 0; v < n; v++)
        if (u != w && distance[u][v] + distance[v][w] == distance[u][w]) add(shortest, u, w, 1u << v);
  return true;
}

static bool covers(Set table[12][12], Set S) {
  Set covered = S;
  for (Set a = S; a; a &= a - 1)
    for (Set b = a & (a - 1); b; b &= b - 1) covered |= table[__builtin_ctz(a)][__builtin_ctz(b)];
  return covered == all;
}

static int least(Set table[12][12], const std::vector<std::vector<Set> >& by_size) {
  for (int k = 2;; k++)
    for (size_t i = 0; i < by_size[k].size(); i++)
      if (covers(table, by_size[k][i])) return k;
}

static bool splits() {
  for (Set S = 1; S < all; S += 2)              // the part that contains the vertex 0
    if (covers(minimal, S) && covers(minimal, all & ~S)) return true;
  return false;
}

int main(int argc, char** argv) {
  n = argc > 1 ? atoi(argv[1]) : 0;
  if (n < 3 || n > 12) { printf("usage: larger_orders n < list\n"); return 2; }
  all = (1u << n) - 1;
  std::vector<std::vector<Set> > by_size(n + 1);
  for (Set S = 0; S <= all; S++) by_size[__builtin_popcount(S)].push_back(S);
  long long count = 0, split = 0, number[13] = {0}, number_shortest[13] = {0};
  char line[256];
  while (fgets(line, sizeof line, stdin)) {
    if ((int)strspn(line, "01") != n * (n - 1) / 2) { printf("ERROR: unexpected line\n"); return 1; }
    memset(out, 0, sizeof out); memset(into, 0, sizeof into);
    memset(minimal, 0, sizeof minimal); memset(shortest, 0, sizeof shortest);
    const char* c = line;
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++, c++) {
        int u = *c == '1' ? i : j, v = i + j - u;
        out[u] |= 1u << v;
        into[v] |= 1u << u;
      }
    if (!shortest_paths()) { printf("ERROR: a tournament is not strong\n"); return 1; }
    for (int u = 0; u < n; u++) longer(u, u, 1u << u, all);
    count++;
    number[least(minimal, by_size)]++;
    number_shortest[least(shortest, by_size)]++;
    split += splits();
  }
  printf("n = %d, strong tournaments: %lld\n", n, count);
  printf("  interval number            ");
  for (int k = 2; k <= n; k++) if (number[k]) printf("  %d: %lld", k, number[k]);
  printf("\n  two disjoint interval sets   %lld\n  only shortest paths allowed", split);
  for (int k = 2; k <= n; k++) if (number_shortest[k]) printf("  %d: %lld", k, number_shortest[k]);
  printf("\n");
  return 0;
}

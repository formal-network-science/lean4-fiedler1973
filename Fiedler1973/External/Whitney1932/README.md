# Whitney 1932: disjoint paths

H. Whitney, *Congruent graphs and the connectivity of graphs*, American Journal of Mathematics 54
(1932), 150–168, the paper's reference [3].

| Lean | Statement | Use in Fiedler 1973 |
| --- | --- | --- |
| [`External.Whitney1932.exists_disjoint_paths`](DisjointPaths.lean#L22) | in a graph with more than `k` vertices that no removal of fewer than `k` vertices disconnects, two distinct vertices are joined by `k` paths with no other common vertex | 4.2, p. 304, with `k = v(G)` |

It is proved from the theorem of Menger type of
[CSLib Frontier](https://github.com/cslib-community/cslib-frontier), which derives it from the
theorem on maximal flows and minimal cuts, not by Whitney's argument.

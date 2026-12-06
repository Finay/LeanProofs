**MSF in O(m log n) comparisons (Borůvka).** There is a constant $C$ such that for every multigraph with $n$ vertices and $m$ edges there is a comparison decision tree that, for every assignment of distinct real weights, outputs a minimum spanning forest after at most $C\,m\,(\lfloor\log_2 n\rfloor + 1)$ weight comparisons.

Rung 1 of the ladder towards `MSTUB.linear`: Borůvka phases, each using $O(m)$ comparisons and at least halving the number of non-isolated vertices.

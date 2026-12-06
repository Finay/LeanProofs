**Sylvester–Gallai theorem.** Let $S$ be a finite set of points in the plane $\mathbb R^2$ that are not all collinear. Then there is an *ordinary line*: a line passing through exactly two points of $S$.

Points are pairs $(x, y) \in \mathbb R \times \mathbb R$. Three points $p, q, r$ are collinear exactly when
$$(q_1 - p_1)(r_2 - p_2) - (q_2 - p_2)(r_1 - p_1) = 0.$$
The hypothesis says some triple in $S$ is not collinear. The conclusion gives distinct $p, q \in S$ such that every $r \in S$ collinear with $p, q$ is $p$ or $q$.

Standard proof (L. M. Kelly): among all pairs (point $P \in S$, line $L$ through at least two points of $S$, with $P \notin L$), choose one minimising the distance from $P$ to $L$. If $L$ contained three points of $S$, two of them would lie weakly on the same side of the foot of the perpendicular from $P$. The line through $P$ and the farther of those two would then be closer to the nearer one than $P$ is to $L$, a contradiction.

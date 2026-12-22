# Background (state of knowledge as of 2025)

- **Laplacian integral graphs** and the question of which integer multisets are Laplacian spectra: Grone–Merris, Merris (1990s). Fallat, Kirkland, Molitierno and Neumann (2005) asked whether $\{0,1,\dots,n-1\}$ is ever a Laplacian spectrum ("$S_{n,n}$ conjecture") and proved it is not for $n\le11$, $n$ prime, and $n\equiv2,3\pmod4$.
- **Goldberger and Neumann (2013)** proved the conjecture for all $n \ge 6\,649\,688\,933$.
- **Basic facts:** a graph with spectrum $S_{n,n}$ and its complement (Laplacian $nI-J-L$) both have it; both are connected; $\sum d(v)=n(n-1)/2$, $\sum d(v)^2=n(n-1)(n-2)/3$ from traces of $L$ and $L^2$; degrees satisfy $2\le d(v)\le n-3$; the Laplacian eigenvalue $1$ and $n-1$ constrain the structure (Faria-type arguments, eigenvector entries). Enumeration of Laplacian integral graphs on few vertices is known for small orders.
- **Tools:** trace/moment identities, interlacing, eigenvector entry bounds, linear-programming certificates for degree sequences, exhaustive search (the sandbox has Python).

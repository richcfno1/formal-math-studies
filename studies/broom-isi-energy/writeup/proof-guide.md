# An exact energy reversal on 35 vertices

Jamal, Chbili and Imran ask whether $E_{\rm ISI}(B(q,a-k,t+k))$ increases for positive $k$ and fixed $q,a,t$ in [Conjecture 1](https://doi.org/10.3390/math13152346). Set $(q,a,t)=(5,6,1)$ and use $k=1,2$.

Each graph has five arms of order seven whose roots form a clique with edge weight $5/2$. Its constant mode has eigenvalue $c=10$, and its four independent zero-sum modes have $c=-5/2$. On each mode we retain a single arm and put $c$ on its root diagonal. Differences between leaves give 4 zero eigenvalues per mode before the step and 3 afterwards. On vectors constant among leaves, expansion along the path gives the remaining factors

$$P_c(x)=(x^2-5(6/7)^2)(x-c)-(30/11)^2x,$$

$$Q_c(x)=(x^2-4(5/6)^2)(x(x-c)-(10/7)^2)-(10/7)^2x(x-c).$$

The four factorizations of the local spectra account for all eigenvalues in both graphs. The [technical note](main.md) gives full eigenvectors and the checks of the following intervals. Each stated $z$ brackets a distinct root between $z/1000$ and $(z+1)/1000$, by opposite signs.

| Factor | Starts $z$ | Absolute sum |
|---|---|---|
| $P_{10}$ | $-2245,1527,10716$ | $[14.487,14.490]$ |
| $P_{-5/2}$ | $-4512,-740,2751$ | $[8.001,8.004]$ |
| $Q_{10}$ | $-2233,-117,2144,10204$ | $[14.696,14.700]$ |
| $Q_{-5/2}$ | $-3318,-1877,396,2298$ | $[7.887,7.891]$ |

The first energy is at least $14.487+4(8.001)=46.491$ and the second is at most $14.700+4(7.891)=46.264$. Thus the energy drops by at least $227/1000$.

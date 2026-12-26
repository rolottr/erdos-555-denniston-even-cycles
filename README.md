# Erdős Problem #555: Weighted Affine-Plane Lower Bounds via Denniston Maximal Arcs and Complement Hyperovals

**Partial result on [Erdős Problem #555](https://www.erdosproblems.com/555):** we establish a sharp weighted affine-plane framework for multicolour even-cycle Ramsey numbers $R_k(C_{2m})$ and prove two explicit infinite families of lower bounds that improve **in the additive term** over both the linear Sun–Yang–Xu–Li (2006) bound $2(k-1)(m-1)+2$ and earlier Erdős Problem a Day reader bounds ($2(k-1)(m-1)+3$ and the uniform affine-plane bound $q^2\lfloor(2m-2)/q\rfloor + q + 2$), by up to $\frac{k-1}{2} - 1$ above the linear bound and up to $q r - q + r$ above the uniform affine-plane bound. **Important literature caveat:** because these affine-plane bounds are linear in $k$ for fixed $m$, they are asymptotically dominated in the small-cycle, many-colour regime (especially $C_4$, $C_6$, and $C_{10}$) by classical incidence-geometry and algebraic constructions (generalized quadrangles/hexagons, Wenger and Lazebnik–Ustimenko–Woldar graphs, and Li–Lih 2009); see the detailed comparison below. The general asymptotic order of $R_k(C_{2m})$ remains open.

## Prior Frontier, Incidence-Geometry Comparison, and Attribution

Let $R_k(C_{2m})$ be the least integer $N$ such that every $k$-colouring of the edges of $K_N$ contains a monochromatic cycle $C_{2m}$.

- **Classical linear baseline (Sun–Yang–Xu–Li 2006, *Graphs Combin.* 22, 283–288; Radziszowski DS1.18, §6.3.2(e)):** $R_k(C_{2m}) \ge 2(k-1)(m-1) + 2$.
- **Quadratic prime-power bound and exact small values (Sun–Yang–Xu–Jiang–Li–Song 2007, *Ars Combin.* 84, 333–343; Sun–Yang–Wang; Radziszowski DS1.18, §6.3.2(a),(f)):**
  - $R_k(C_{2m}) \ge k^2 + 2m - k$ for prime power $k$ with $2m \ge k + 1$;
  - Exact value **$R_5(C_6) = 26$** (already exceeding the uniform affine-plane baseline $R_5(C_6) \ge 22$ below), and $18 \le R_4(C_6) \le 20$.
- **Incidence-geometry and algebraic lower bounds for small cycles ($C_4, C_6, C_{10}$) with many colours:**
  - **Benson (1966)** (*Canad. J. Math.* 18, 1091–1094) constructed $(q+1)$-regular incidence graphs of generalized quadrangles $Q(4,q)$ (girth $8$, $C_6$-free, $2(q^3+q^2+q+1)$ vertices) and generalized hexagons $H(q)$ (girth $12$, $C_{10}$-free, $2(q^5+q^4+q^3+q^2+q+1)$ vertices). **Wenger (1991)** (*J. Combin. Theory Ser. B* 52, 113–116) and **Lazebnik–Ustimenko–Woldar (1995)** (*Bull. AMS* 32, 73–79) gave explicit algebraic $C_6$-free and $C_{10}$-free bipartite families ($W_3(q), W_5(q), D(k,q)$) on $2q^3$ and $2q^5$ vertices.
  - Using finite-geometry and algebraic edge-colourings, **Chung–Graham (1975)** (*J. Combin. Theory Ser. B* 18, 164–169), **Lazebnik–Woldar (2000, 2001)** (*J. Combin. Theory Ser. B* 79, 172–176; *J. Graph Theory* 38, 65–86), **Lazebnik–Mubayi (2002)** (*Adv. Appl. Math.* 28, 544–559), and **Li–Lih (2009)** (*European J. Combin.* 30, 114–118; Radziszowski DS1.18, §6.3.2(b),(g)) established superlinear growth in $k$:
    - $R_k(C_4) \ge k^2 + 2$ for prime powers $k$ (and $k^2 - k + 2$ for prime powers $k-1$, vs. upper bound $R_k(C_4) \le k^2 + k + 1$ of Chung–Graham, formalised in Lean 4 by `tunaovul`, Palomar `PALOMAR-2026-12-19-000142`),
    - $R_k(C_6) = \Theta(k^{3/2})$ (Li–Lih 2009),
    - $R_k(C_{10}) = \Theta(k^{5/4})$ (Li–Lih 2009).
  - **What this implies for our bounds:** The weighted affine-plane bounds of Theorems 1–3 give $R_k(C_{2m}) \ge 2(k-1)(m-1) + r + 2$, which is **linear in $k$** ($4k + O(1)$ for $C_6$, $8k + O(1)$ for $C_{10}$). Consequently:
    1. For fixed $C_6$ or $C_{10}$ with large $k$, the incidence-geometry bounds $\Theta(k^{3/2})$ and $\Theta(k^{5/4})$ strictly dominate our linear bounds.
    2. Even for the concrete small-cycle, many-colour instances in our table ($R_9(C_6) \ge 38$, $R_{17}(C_6) \ge 70$, $R_{17}(C_{10}) \ge 138$), we do **not** claim them as unconditional improvements on the Ramsey literature without a direct comparison against explicit finite-geometry / algebraic colourings (generalized quadrangles/hexagons, Wenger/LUW decompositions, and Li–Lih's finite-$q$ constructions; note for scale that $17^{3/2} \approx 70.1$ is already at the level of $70$, and at $k = 5$ the exact value $R_5(C_6) = 26$ already beats the affine-plane baseline $22$).
    3. The proven gain of Theorems 1–3 is specifically **in the additive term** over the linear bound $2(k-1)(m-1)+2$ and earlier EPAD affine-plane reader bounds (`2ymuu8`, `eccehc`), and is most relevant in the **large-cycle regime** ($2m \ge k + 1$, where $R_k(C_{2m}) = \Theta_k(m)$ is linear in $m$, upper-bounded by $2(k - 1/2)m + o(m)$ per DS1.18 §6.3.2(j); e.g., $R_9(C_{14}) \ge 102$, $R_9(C_{16}) \ge 116$, and $R_{17}(C_{26}) \ge 394$ also exceed the `[SunYJLS]` formula $k^2 + 2m - k = 86, 88, 298$ respectively).
- **Recent verified partial results on Erdős Problem a Day (Dec 22, 2026):**
  - **Ivaj** ([`2ymuu8`](https://erdosproblemaday.com/submission/2ymuu8), Lean 4) and **jartox11** ([`eccehc`](https://erdosproblemaday.com/submission/eccehc)) proved:
    1. $R_k(C_{2m}) \ge 2(k-1)(m-1) + 3$ for all $k \ge 3, m \ge 2$, and
    2. $R_{q+1}(C_{2m}) \ge q^2 \lfloor (2m-2)/q \rfloor + q + 2$ for prime powers $q \le 2m - 2$ (equivalently $2(k-1)(m-1) + k + 1$ when $q \mid (2m-2)$).
  - In the write-up of `eccehc`, jartox11 also noted the $r = 2$ hyperoval variant giving $2(k-1)(m-1) + 4$ when $q = 2^h \ge 4$, $2m - 2 \equiv 2 \pmod q$, and $2m - 2 > q$.
- **Other related context:** OEIS [A389313](https://oeis.org/A389313) tracks related 2-colour cycle values.

## Main Results

Write $2m - 2 = q s + r$ with $s = \lfloor(2m-2)/q\rfloor \ge 0$ and $0 \le r \le q - 1$.

### Theorem 1 (Weighted Affine-Plane Master Bound and Exact Linear-Program Ceiling)

Let $\Pi$ be any affine plane of order $q \ge 2$ (e.g., $\mathrm{AG}(2, q)$ for any prime power $q$) and let $w : \Pi \to \mathbb{Z}_{\ge 0}$ satisfy $\sum_{p \in L} w(p) \le 2m - 2$ for every line $L$ of $\Pi$. Then:

1. **Lower bound:**
   $$R_{q+1}(C_{2m}) \ge \sum_{p \in \Pi} w(p) + q + 2.$$
   In particular, for any $(|S|, r)$-arc $S \subseteq \Pi$ (every line meets $S$ in at most $r$ points), taking $w(p) = s + \mathbf{1}_S(p)$ gives:
   $$R_{q+1}(C_{2m}) \ge q^2 s + |S| + q + 2.$$
2. **Exact ceiling over all integer weightings:** Every nonnegative integer weighting $w : \Pi \to \mathbb{Z}_{\ge 0}$ with line sums at most $2m - 2$ satisfies:
   $$\sum_{p \in \Pi} w(p) \le \begin{cases} q^2 s & \text{if } r = 0, \\ q^2 s + q r - q + r & \text{if } 1 \le r \le q - 1. \end{cases}$$
   When $1 \le r \le q - 1$, equality holds **if and only if** $w(p) = s + \mathbf{1}_S(p)$ where $S$ is a **maximal $(q r - q + r, r)$-arc** in $\Pi$ (yielding $R_{q+1}(C_{2m}) \ge 2q(m-1) + r + 2$). Moreover, strict improvement over $2q(m-1) + 3$ holds if and only if $|S| \ge q r - q + 2$.

### Theorem 2 (Explicit Denniston Maximal-Arc Family — Unbounded Gain $+(2^b - 1)$)

For every integer $h \ge 2$ ($q = 2^h$, $k = 2^h + 1$ colours), every $b \in \{1, \dots, h - 1\}$ ($r = 2^b$), and every $m \ge 1 + 2^{b-1}$ with $2m - 2 \equiv 2^b \pmod{2^h}$ (including the small-cycle regime $2m - 2 = 2^b < q$ where $s = 0$):
$$R_{2^h + 1}(C_{2m}) \ge 2 \cdot 2^h (m - 1) + 2^b + 2 = 2(k-1)(m-1) + r + 2.$$
This achieves the exact ceiling of Theorem 1, strictly beats $2(k-1)(m-1) + 3$ by **$2^b - 1$** (up to $\frac{k-1}{2} - 1$, unbounded as $k$ grows), strictly beats the uniform affine-plane bound $q^2 s + q + 2$ by $q r - q + r$, and generalizes the $r = 2$ hyperoval case to all powers of $2$ with an explicit self-contained algebraic construction.

### Theorem 3 (Explicit Non-Power-of-2 Family for $r = q - 2$)

For every integer $h \ge 3$ ($q = 2^h \ge 8$, $k = 2^h + 1$) and every $m \ge q/2$ with $2m - 2 \equiv q - 2 \pmod q$ (note that $r = q - 2 \ge 6$ is never a power of $2$), the explicit arc
$$S = \{(x, y) \in \mathbb{F}_q^2 : x \ne 0,\ y \ne 0,\ y \ne x^2\}$$
has cardinality $q^2 - 3q + 2$ and meets every line of $\mathrm{AG}(2, q)$ in at most $q - 2$ points, yielding:
$$R_{2^h + 1}(C_{2m}) \ge 2 \cdot 2^h (m - 1) + 4 = 2(k-1)(m-1) + 4.$$
This strictly beats both $2(k-1)(m-1) + 3$ (by $+1$) and the uniform affine-plane bound $q^2 s + q + 2$ (by $q^2 - 3q + 2$) for an infinite family of non-power-of-2 remainders.

**Remark (Boundary Obstructions):** For $r = 1$, $|S| \le 1$, and for $r = q - 1$, every $1$-fold blocking set of $\mathrm{AG}(2, q)$ has size at least $2q - 1$ (Jamison / Brouwer–Schrijver), so $|S| \le (q-1)^2 = q(q-1) - q + 1$; hence neither $r = 1$ nor $r = q - 1$ can beat $+3$ via Theorem 1. Similarly, the complement-curve construction $T = \{x=0\} \cup \{y=0\} \cup \{y=f(x)\}$ ($f(0)=0$) requires both $x \mapsto f(x)$ and $x \mapsto f(x)/x$ to be bijections on $\mathbb{F}_q^*$, which is impossible in odd characteristic because $\prod_{x \in \mathbb{F}_q^*} f(x) = -1$ and $\prod_{x \in \mathbb{F}_q^*} (f(x)/x) = (-1)/(-1) = +1 \ne -1$.

---

## Self-Contained Proofs

### Proof of Theorem 1

**Construction (Part 1).** Let $N = \sum_{p \in \Pi} w(p) + (q + 1)$. Take vertex set
$$V = \left(\bigsqcup_{p \in \Pi} B_p\right) \sqcup \{x_0, x_1, \dots, x_q\}, \qquad |B_p| = w(p),$$
where the $q + 1$ parallel classes of $\Pi$ are indexed by $c \in \{0, 1, \dots, q\}$. Colour every edge of $K_N$ with colours in $\{0, \dots, q\}$ as follows:
1. For distinct $u, v \in B_p$ (intra-cluster edges): colour $0$.
2. For $u \in B_{p_1}, v \in B_{p_2}$ with $p_1 \ne p_2$: colour $c$, the parallel class of the unique line through $p_1$ and $p_2$.
3. For each $c \in \{0, \dots, q\}$ and every cluster vertex $v \in \bigsqcup_{p \in \Pi} B_p$: colour edge $(x_c, v)$ with colour $c$.
4. For $0 \le a < b \le q$: colour edge $(x_a, x_b)$ with colour $a$.

Fix any colour $c \in \{0, \dots, q\}$ and consider the monochromatic subgraph $G_c$:
- Every hub $x_a$ with $a < c$ has degree $0$ in $G_c$ (its edges to clusters have colour $a$, to $x_d$ with $d > a$ have colour $a$, and to $x_d$ with $d < a$ have colour $d < a < c$).
- Every hub $x_b$ with $b > c$ has degree $1$ in $G_c$, incident only to $x_c$, so it lies in no cycle of $G_c$.
- Deleting the single vertex $x_c$ from $G_c \setminus \{x_a : a \ne c\}$ partitions the cluster vertices into $q$ disjoint components, one per line $L$ of parallel class $c$, with vertex set $U_L = \bigsqcup_{p \in L} B_p$ of size $\sum_{p \in L} w(p) \le 2m - 2$.

Hence every 2-connected component (block) of $G_c$ has size at most $(2m - 2) + 1 = 2m - 1 < 2m$. Because every simple cycle lies entirely inside a single 2-connected component, $G_c$ contains no cycle of length $\ge 2m$, and in particular no $C_{2m}$. Thus $R_{q+1}(C_{2m}) \ge N + 1$.

**Sharp Ceiling (Part 2).** If $r = 0$, partitioning $\Pi$ into $q$ lines of one parallel class immediately gives $\sum_{p \in \Pi} w(p) \le q(2m - 2) = q^2 s$. Now assume $1 \le r \le q - 1$. If $w(p) \le s$ for all $p \in \Pi$, then $\sum_p w(p) \le q^2 s < q^2 s + q r - q + r$. Otherwise pick $p_0 \in \Pi$ with $w(p_0) = \max_p w(p) \ge s + 1$. Summing $\sum_{p \in L} w(p) \le 2m - 2 = q s + r$ over all $q + 1$ lines through $p_0$ counts every $p \ne p_0$ once and $p_0$ exactly $q + 1$ times:
$$\sum_{p \in \Pi} w(p) + q \cdot w(p_0) = \sum_{L \ni p_0} \sum_{p \in L} w(p) \le (q + 1)(q s + r).$$
Since $w(p_0) \ge s + 1$,
$$\sum_{p \in \Pi} w(p) \le (q + 1)(q s + r) - q(s + 1) = q^2 s + q r - q + r.$$
Equality forces $w(p_0) = s + 1$ (hence $w(p) \le s + 1$ for all $p$) and $\sum_{p \in L} w(p) = q s + r$ for every line $L$ through any point $p_0$ with $w(p_0) = s + 1$. Letting $S = \{p \in \Pi : w(p) = s + 1\}$, the line-sum condition at equality forces $w(p) = s$ for all $p \notin S$ (any point with $w(p) \le s - 1$ would lie on a line with some $p_0 \in S$ and drop its sum below $q s + r$, or else $S = \emptyset$) and forces $|L \cap S| = r$ on every line meeting $S$; hence $S$ is a maximal $(q r - q + r, r)$-arc in $\Pi$. $\square$

### Proof of Theorem 2 (Self-Contained Denniston Arc Proof)

Let $q = 2^h$ ($h \ge 2$), choose $\beta \in \mathbb{F}_q$ with $\mathrm{Tr}_{\mathbb{F}_q/\mathbb{F}_2}(\beta) = 1$, and define $Q(x, y) = x^2 + x y + \beta y^2$ on $\mathbb{F}_q^2$. Let $H \le (\mathbb{F}_q, +)$ be any $\mathbb{F}_2$-linear subspace of cardinality $r = 2^b$ ($1 \le b \le h - 1$), and set
$$D(H) = \{(x, y) \in \mathbb{F}_q^2 : Q(x, y) \in H\}.$$

1. **Anisotropy:** If $Q(x, y) = 0$ with $y \ne 0$, setting $t = x/y$ gives $t^2 + t + \beta = 0$, so $0 = \mathrm{Tr}(t^2 + t) = \mathrm{Tr}(\beta) = 1$, a contradiction. If $y = 0$, $x^2 = 0 \implies x = 0$. Thus $Q(x, y) = 0 \iff (x, y) = (0, 0)$.
2. **Cardinality:** For any nonzero $(u, v)$ and $\lambda \in \mathbb{F}_q^*$, $Q(\lambda u, \lambda v) = \lambda^2 Q(u, v)$. Since $\lambda \mapsto \lambda^2$ is a bijection on $\mathbb{F}_q^*$ in characteristic $2$, each of the $q + 1$ lines through $(0, 0)$ hits $\{Q = c\}$ in a unique point for every $c \in \mathbb{F}_q^*$. Therefore $|D(H)| = 1 + (r - 1)(q + 1) = q r - q + r$.
3. **Line intersections $|L \cap D(H)| \in \{0, r\}$:**
   - *Vertical line $x = 0$:* $Q(0, y) = \beta y^2 \in H \iff y \in \sqrt{\beta^{-1} H}$, giving $|H| = r$ points.
   - *Vertical line $x = x_0 \ne 0$:* Substituting $y = x_0 u$ gives $Q(x_0, x_0 u) = x_0^2(1 + u + \beta u^2) \in H \iff f(u) \in x_0^{-2} H + 1$, where $f(u) = \beta u^2 + u$. The $\mathbb{F}_2$-linear map $f$ has kernel $\{0, \beta^{-1}\}$ of size $2$, so its image is the codimension-$1$ hyperplane $W = \{w \in \mathbb{F}_q : \mathrm{Tr}(\beta w) = 0\}$ (since $\mathrm{Tr}(\beta(\beta u^2 + u)) = \mathrm{Tr}((\beta u)^2 + \beta u) = 0$). Because $\mathrm{Tr}(\beta \cdot 1) = 1$, $1 \notin W$, so the affine subspace $x_0^{-2} H + 1$ of size $r$ meets $W$ in either $0$ or $r/2$ elements. Lifting each element via the 2-to-1 map $f$ yields $0$ or $r$ solutions.
   - *Non-vertical line $y = a x + d$:* In characteristic $2$, $Q(x, a x + d) = A x^2 + d x + \beta d^2$ where $A = 1 + a + \beta a^2 = Q(1, a) \ne 0$. If $d = 0$, $A x^2 \in H$ has $r$ solutions. If $d \ne 0$, substituting $x = (d/A) u$ gives $u^2 + u \in (A/d^2)(H + \beta d^2)$. The 2-to-1 map $g(u) = u^2 + u$ has image $W_0 = \{w : \mathrm{Tr}(w) = 0\}$, and $\mathrm{Tr}((A/d^2)\beta d^2) = \mathrm{Tr}(\beta + \beta a + (\beta a)^2) = \mathrm{Tr}(\beta) = 1$, so $(A/d^2)\beta d^2 \notin W_0$. Hence the intersection with $W_0$ has size $0$ or $r/2$, giving $0$ or $r$ solutions.

Applying Theorem 1 with $S = D(H)$ gives $R_{q+1}(C_{2m}) \ge q^2 s + (q r - q + r) + q + 2 = q(q s + r) + r + 2 = 2q(m-1) + r + 2$. $\square$

### Proof of Theorem 3

Let $q = 2^h \ge 8$ and $T = \mathbb{F}_q^2 \setminus S = \{(x, y) \in \mathbb{F}_q^2 : x = 0 \text{ or } y = 0 \text{ or } y = x^2\}$. Counting disjoint pieces gives $|T| = q + (q - 1) + (q - 1) = 3q - 2$, so $|S| = q^2 - 3q + 2$. Every line $L$ of $\mathrm{AG}(2, q)$ meets $T$ in at least $2$ points:
- Vertical $x = c$: if $c = 0$, $q \ge 2$ points; if $c \ne 0$, $(c, 0)$ and $(c, c^2)$ are distinct.
- Horizontal $y = c$: if $c = 0$, $q \ge 2$ points; if $c \ne 0$, $(0, c)$ and $(\sqrt{c}, c)$ are distinct (using bijectivity of $x \mapsto x^2$ on $\mathbb{F}_{2^h}$).
- Sloped $y = a x + b$ ($a \ne 0$): if $b = 0$, $(0, 0)$ and $(a, a^2)$ are distinct; if $b \ne 0$, $(0, b)$ and $(b/a, 0)$ are distinct.

Thus $|L \cap S| = q - |L \cap T| \le q - 2$ for every line $L$. Applying Theorem 1 with $r = q - 2$ gives $R_{q+1}(C_{2m}) \ge q^2 s + (q^2 - 3q + 2) + q + 2 = q(q s + q - 2) + 4 = 2q(m-1) + 4$. $\square$

---

## Verified Concrete Instances

The table below lists concrete instances verified by both `verify.py` and `verify_independent.cpp`, showing the **additive gain** over the EPAD linear bound $2(k-1)(m-1)+3$ and uniform affine-plane bound, alongside the literature comparison (exact values, `[SunYJLS]` $k^2+2m-k$ where $2m \ge k+1$, and incidence-geometry caveats for small cycles $C_6, C_{10}$ with many colours):

| Case | $k = q+1$ | Cycle $C_{2m}$ | Family | $N$ | Affine-Plane Bound | Linear $+3$ | Uniform Affine | Additive Gain (vs Linear / Uniform) | Literature Comparison |
|---|---:|---:|---|---:|---:|---:|---:|---:|---|
| Baseline ($r=0$) | 5 | $C_6$ | Empty ($r=0$) | 21 | $R_5(C_6) \ge 22$ | 19 | 22 | baseline | **Exact $R_5(C_6) = 26$** (`[SunYJLS]`, `[SunYW]`) beats affine baseline |
| Baseline ($r=2$) | 5 | $C_8$ | Denniston $r=2$ | 27 | $R_5(C_8) \ge 28$ | 27 | 22 | +1 (jartox11 remark) | `[SunYJLS]` $k^2+2m-k = 28$ (matches) |
| Denniston | **9** | **$C_6$** | Denniston $r=4, s=0$ | **<!-- const:new_R9_C6_r4_N -->37<!-- /const -->** | **$R_9(C_6) \ge$ <!-- const:new_R9_C6_r4_lb -->38<!-- /const -->** | 35 | N/A ($q > 4$) | **+3** | Small cycle ($C_6$); compare against GQ / Wenger / Li–Lih $\Theta(k^{3/2})$ |
| Complement | **9** | **$C_8$** | Comp $r=6, s=0$ | **<!-- const:new_R9_C8_r6_N -->51<!-- /const -->** | **$R_9(C_8) \ge$ <!-- const:new_R9_C8_r6_lb -->52<!-- /const -->** | 51 | N/A ($q > 6$) | **+1** | $2m < k+1$; additive gain over linear $+3$ |
| Denniston | **9** | **$C_{14}$** | Denniston $r=4, s=1$ | **<!-- const:new_R9_C14_r4_N -->101<!-- /const -->** | **$R_9(C_{14}) \ge$ <!-- const:new_R9_C14_r4_lb -->102<!-- /const -->** | 99 | 74 | **+3 / +28** | Large cycle ($2m \ge k+1$); exceeds `[SunYJLS]` $k^2+2m-k = 86$ |
| Complement | **9** | **$C_{16}$** | Comp $r=6, s=1$ | **<!-- const:new_R9_C16_r6_N -->115<!-- /const -->** | **$R_9(C_{16}) \ge$ <!-- const:new_R9_C16_r6_lb -->116<!-- /const -->** | 115 | 74 | **+1 / +42** | Large cycle ($2m \ge k+1$); exceeds `[SunYJLS]` $k^2+2m-k = 88$ |
| Denniston | **17** | **$C_6$** | Denniston $r=4, s=0$ | **<!-- const:new_R17_C6_r4_N -->69<!-- /const -->** | **$R_{17}(C_6) \ge$ <!-- const:new_R17_C6_r4_lb -->70<!-- /const -->** | 67 | N/A ($q > 4$) | **+3** | Small cycle ($C_6$); compare against GQ / Wenger / Li–Lih $\Theta(k^{3/2})$ ($17^{3/2} \approx 70.1$) |
| Denniston | **17** | **$C_{10}$** | Denniston $r=8, s=0$ | **<!-- const:new_R17_C10_r8_N -->137<!-- /const -->** | **$R_{17}(C_{10}) \ge$ <!-- const:new_R17_C10_r8_lb -->138<!-- /const -->** | 131 | N/A ($q > 8$) | **+7** | Small cycle ($C_{10}$); compare against GH / LUW / Li–Lih $\Theta(k^{5/4})$ |
| Complement | **17** | **$C_{16}$** | Comp $r=14, s=0$ | **<!-- const:new_R17_C16_r14_N -->227<!-- /const -->** | **$R_{17}(C_{16}) \ge$ <!-- const:new_R17_C16_r14_lb -->228<!-- /const -->** | 227 | N/A ($q > 14$) | **+1** | $2m < k+1$; additive gain over linear $+3$ |
| Denniston | **17** | **$C_{26}$** | Denniston $r=8, s=1$ | **<!-- const:new_R17_C26_r8_N -->393<!-- /const -->** | **$R_{17}(C_{26}) \ge$ <!-- const:new_R17_C26_r8_lb -->394<!-- /const -->** | 387 | 274 | **+7 / +120** | Large cycle ($2m \ge k+1$); exceeds `[SunYJLS]` $k^2+2m-k = 298$ |
| Denniston | **33** | **$C_{18}$** | Denniston $r=16, s=0$ | **<!-- const:new_R33_C18_r16_N -->529<!-- /const -->** | **$R_{33}(C_{18}) \ge$ <!-- const:new_R33_C18_r16_lb -->530<!-- /const -->** | 515 | N/A ($q > 16$) | **+15** | $2m < k+1$; additive gain over linear $+3$ |

## Reproduction and Dual Independent Verification

1. **Pure-Python stdlib verifier** (zero external dependencies, `< 1 s`):
   ```sh
   python3 verify.py
   python3 verify.py --self-test
   python3 verify.py --planted-fault   # exits with code 10 + VIOLATION:
   ```
2. **Independent C++17 verifier** (uses a distinct trace-1 element $\beta$, independent recursive Tarjan biconnected-component audit, plus direct brute-force DFS cycle search on $N \le 69$ and a brute-force planted-fault $C_6$ detection at $N = 38$):
   ```sh
   g++ -O2 -std=c++17 verify_independent.cpp -o verify_independent && ./verify_independent
   ```

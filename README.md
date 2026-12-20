# Finite images and radicals in rank two

Can one replace the log radical of a binary form by the sizes of finite module images in an effective Diophantine height inequality? For a complete normalized splitting, the largest images over the local discrete valuation rings recover every unramified prime contribution exactly. The remaining loss is bounded by the log discriminant. This lets us bound the Plücker height of the evaluation-normalized plane in terms of finite images with an explicit error depending on the field and rows.

Completeness matters. Over $\mathbb Q(i)$, dropping a single conjugate loses half the log radical of $a^2+1$ along a family of rational points. That loss is unbounded with the field fixed. The Gaussian proof uses Mathlib and the local development with no OAI imports.

## Five compared results

The [Lean statements](RankTwoFiniteImages/Challenge.lean) and [Comparator configuration](comparator.json) select the following theorems in `RankTwoFiniteImages`.

1. [`rank2_finite_image_radical_comparison`](RankTwoFiniteImages/Radical.lean) bounds the loss for a complete splitting.
2. [`rank2_intrinsic_finite_image_inequality`](RankTwoFiniteImages/Descent.lean) proves (I) for reduced rational points.
3. [`actual_maximum`](RankTwoFiniteImages/Module.lean) identifies each local term with the log of an attained maximum image size.
4. [`gaussian_sublist_exact_formula`](RankTwoFiniteImages/Gaussian.lean) computes the cost after one conjugate is omitted.
5. [`gaussian_sublist_unbounded_deficit`](RankTwoFiniteImages/Gaussian.lean) shows that no field-dependent additive error can repair this comparison for arbitrary sublists.

## Input and normalization

Write $F(X,Y)=\sum_j f_j X^j Y^{m-j}$ with $f\in\mathbb Z[X]$ primitive and separable over $\mathbb Q$, $m\ge 2$ and $\deg f\in\{m-1,m\}$. This allows a simple factor $Y$. Supply a number field $K$ of degree $d$ and a [`Split`](RankTwoFiniteImages/Defs.lean) witness. It records a nonzero scalar $c$, pairwise nonproportional rows $L_i$ with at least one coefficient equal to one in each row, the polynomial factorization $f=c\prod_i L_i(X,1)$ over $K$, and the corresponding identity for $F$ on all integral pairs. Constructing the splitting field is outside the result.

Take $x=(a,q)\in\mathbb Z^2$ with $n=|F(a,q)|\ne 0$. All logs are natural. Put $N_F=\log\operatorname{rad}(n)$ and $D=\log|\Delta_K|$. The radical counts each prime once. At a finite place $v$ above $p$, write $e_v,f_v$ for ramification index and residue degree. In [Mathlib's normalization](RankTwoFiniteImages/Places.lean), $-\log|p|_v=e_v f_v\log p$. Define

$$
u_{iv}=\log\|L_i\|_v-\log|L_i(x)|_v,\qquad
\mathcal M(x)=\frac1d\sum_{p\mid n}\sum_{v\mid p}
\min\{\max_i u_{iv},e_v f_v\log p\}.
$$

The norm is the sup norm. For a retained sublist we use the same prime support of the full value.

## Why a maximum of local images detects the radical

At each $v\mid p$, take $R$ to be the localization of the ring of integers at $v$ with maximal ideal $\mathfrak m$. Put $\ell=(\max_i u_{iv})/(f_v\log p)$. The contacts are nonnegative integral multiples of $f_v\log p$, so the floor in `localLength` loses nothing. The [local image theorem](RankTwoFiniteImages/Module.lean) identifies the clipped term with

$$
\log\max_{\phi}\#\operatorname{im}\phi,\qquad
\phi:R/\mathfrak m^\ell\longrightarrow R/\mathfrak m^{e_v}
\quad R\text{-linear}.
$$

The [cyclic case of the DVR image theorem](https://github.com/saasom/heights-from-finite-images/blob/9db52e082a81acf1f6d16e511d6d8b69772f2834/FiniteImages/Local.lean) gives attainment. For coprime $a,q$, the source also has a lattice description. Send $y\in\mathcal O_K^2$ to $ay_2-qy_1$ modulo the prime power and localize. Bézout gives surjectivity. The kernel consists exactly of vectors with every $L_i(y)/L_i(x)$ integral at $v$.

For the complete list, [multiplicativity of the Gauss norm](RankTwoFiniteImages/Gauss.lean) and primitivity give $\sum_i u_{iv}/(e_v f_v)=\operatorname{ord}_p(n)\log p$. Thus every place above a divisor prime has a positive contact. At an unramified prime, $e_v=1$, so one such contact already fills the target. Summing the caps over $v\mid p$ and dividing by $d$ gives $\log p$. At a ramified prime the loss is at most $\log p$, and each such prime divides $\Delta_K$. Consequently [the global comparison](RankTwoFiniteImages/Radical.lean) gives, even without coprimality,

$$
0\le N_F-\mathcal M(x)\le D.
$$

## From the radical to the intrinsic inequality (I)

Assume $a,q$ are coprime. Put $h(x)=\log\max(|a|,|q|)$, let $h_L$ be the largest absolute logarithmic projective row height, and let $g$ be the Plücker height of the column plane of the matrix with rows $L_i/L_i(x)$. Heights sum local log sup norms with real and complex multiplicities one and two, then divide by $d$.

[Clearing denominators](RankTwoFiniteImages/Plucker.lean) gives coordinates $\det(L_i,L_j)\prod_{k\ne i,j}L_k(x)$ for $i\ne j$ and the bound $g\le(m-2)h(x)+mh_L+(m-1)\log 2$. Conversely, for $m\ge3$, [the inversion argument](RankTwoFiniteImages/Inversion.lean) proves

$$
h(x)\le g+3h_L+2\log 2.
$$

Cramer's rule recovers a common nonzero multiple of both input coordinates from two minors sharing a row. Each local bound uses those same three rows and two triangle factors. The product formula removes the common scalar. With just two rows, $g=0$.

For every real $\eta>0$, [`rank2_intrinsic_finite_image_inequality`](RankTwoFiniteImages/Descent.lean) proves unconditionally on the stated domain

$$
g\le (1+\eta)\mathcal M(x)+C(m,\eta)(1+h_L+D). \tag{I}
$$

Put $\varepsilon=\eta/(1+\eta)$ and $T=$ `tower m ⌈1/ε⌉₊` as defined in [Defs](RankTwoFiniteImages/Defs.lean). The exact coefficient is

$$
C(m,\eta)=(1+\eta)\bigl(8+2m+m(1+2m)T\bigr).
$$

For $m\ge3$, [the coefficient estimate](RankTwoFiniteImages/Coefficients.lean) combines the archimedean coefficient sum estimate and finite Gauss norms to give $A=1+\log\sum_j|f_j|\le 1+m(h_L+\log 2)$. The imported [`EffectiveGranville.effective_granville_additive`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Solution.lean#L23-L31) gives $(m-2-\varepsilon)h(x)<N_F+m A R$ at every height. Here $R$ is its [Granville cutoff](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Statement.lean) at the same parameters. The lemma `cutoff_bound` propagates $\exp(1)<3$ through the ceilings to prove $R\le T$. After rounding the reciprocal tolerance the majorant uses only natural-number arithmetic. Its size makes numerical evaluation impractical.

Substitute $N_F\le\mathcal M(x)+D$ into the radical bound. The proof uses the coefficient-five corollary of the sharper inversion to absorb $\varepsilon h(x)$ into the bound for $g$. The two-row case follows separately from $g=0$. The descent uses the explicit clipped sum. Its interpretation as maximum images is proved separately in [Module](RankTwoFiniteImages/Module.lean).

## The cubic over the rationals gives effective abc

Take coprime positive integers $a,b$ and set $q=b$. Work over $K=\mathbb Q$ (field degree $d=1$) with form degree $m=3$, scalar $1$ and rows $X,Y,X+Y$ in that order. In the [Lean definitions](RankTwoFiniteImages/Defs.lean) this gives $L=((1,0),(0,1),(1,1))$ and $f(X)=X(X+1)$. The polynomial is primitive with distinct roots $0,-1$ and degree $m-1$. The row $Y$ contributes $1$ in the affine chart. Homogenization gives $F(X,Y)=XY(X+Y)$ on every integral pair. Each row has a coefficient equal to one and the three wedges in increasing index order are $1,1,-1$. Thus `Split` holds and $n=ab(a+b)>0$.

The evaluations are $a,b,a+b$. Multiplying each wedge by the remaining evaluation gives the [cleared minors](RankTwoFiniteImages/Plucker.lean) in `Fin 3` order

$$
(\mathrm{minor}_{01},\mathrm{minor}_{02},\mathrm{minor}_{12})=(a+b,b,-a).
$$

Reversing a pair negates its minor and the diagonal is zero. At each finite place the maximum absolute value is one since the entries are integral and at least one of $a,b$ is a unit by [coprimality](RankTwoFiniteImages/Heights.lean#L81-L87). At the single real place the maximum is $a+b$. Its multiplicity and the degree divisor in `total` are both one, so `plane` gives $g=\log(a+b)$ exactly. Every row has sup norm one at every place, hence `rowHeight` gives $h_L=0$.

Since $\Delta_{\mathbb Q}=1$, `disc` gives $D=0$. Write $r=\operatorname{rad}(n)=\prod_{p\mid n}p$, with each prime included once as in `Nat.primeFactors`. Now [`rank2_finite_image_radical_comparison`](RankTwoFiniteImages/Radical.lean#L66-L69) gives $0\le\log r-\mathcal M(a,b)\le0$. Thus `cost` is exactly $\log r$.

For every real $\eta>0$, [inequality (I)](RankTwoFiniteImages/Descent.lean#L70-L86) becomes $\log(a+b)\le(1+\eta)\log r+C(3,\eta)$. Exponentiating gives

$$
a+b\le \exp(C(3,\eta))\,\operatorname{rad}(ab(a+b))^{1+\eta},
\qquad C(3,\eta)=(1+\eta)(14+21T).
$$

Here $T$ is `tower 3 ⌈1/ε⌉₊` with $\varepsilon=\eta/(1+\eta)$.

### Relation to the literature

The classical **Masser–Oesterlé abc conjecture** ([Masser 1985, “Open problems”, ref. 50 in Waldschmidt](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/abcLahoreProceedings.pdf), [Oesterlé 1988, §I.3, Conjecture 3](https://www.numdam.org/item/SB_1987-1988__30__165_0/)) asks for $c\le K_\eta r^{1+\eta}$ with $c=a+b$ and $K_\eta$ independent of the triple. Inequality (I) gives the effective choice $K_\eta=\exp(C(3,\eta))$. The Lean definition [`constant`](RankTwoFiniteImages/Defs.lean#L70-L77) specifies its logarithm explicitly in a noncomputable section. For rational $\eta>0$ the ceiling is computable by integer arithmetic. The cubic calculation here is a corollary in prose of the two compared inequalities.

In [Theorem 5 of his 1998 paper](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf#page=4), Granville assumes abc to bound radicals for fixed squarefree binary forms, with a constant depending on the form and tolerance. In the remark immediately after the theorem he identifies $XY(X+Y)$ as the abc case.

The unconditional estimates of Stewart and Yu give $\log c\ll_\delta r^{2/3+\delta}$ for every $\delta>0$ ([1991](https://doi.org/10.1007/BF01445201)) and $\log c\ll r^{1/3}(\log r)^3$ ([2001, Theorem 1](https://doi.org/10.1215/S0012-7094-01-10815-6)). These estimates bound $c$ exponentially in a power of $r$. The cubic gives a power bound for $c$ itself.

### Where the effective bound enters

The arithmetic input already implies effective abc before the finite-image comparison. The pinned revision of [`saasom/effective-granville-ridout-roth` at `c9639a711c8d4546fa6b61c793086f47a74edbe7`](https://github.com/saasom/effective-granville-ridout-roth/tree/c9639a711c8d4546fa6b61c793086f47a74edbe7) is registered as [PALOMAR-2026-12-15-000053](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000053) ([archived commit](https://github.com/PalomarArchive/saasom--effective-granville-ridout-roth--ce4c7635081c/tree/c9639a711c8d4546fa6b61c793086f47a74edbe7)). Its [`Solution.lean`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Solution.lean#L23-L31) proves `EffectiveGranville.effective_granville_additive` for primitive integral $f$ separable over $\mathbb Q$, of degree $m$ or $m-1$ with $m\ge2$, coprime integer coordinates, nonzero homogeneous value and $0<\varepsilon\le1$. The parameter called `d` there is our $m$. The point is rational even when a larger field is used to split the form.

For this cubic $A=1+\log 2$. With $R$ equal to `granvilleCutoff 3 ⌈1/ε⌉₊` the imported theorem gives

$$
(1-\varepsilon)\log\max(a,b)<\log r+3(1+\log 2)R.
$$

Since $1/(1-\varepsilon)=1+\eta$ and $a+b\le2\max(a,b)$, this alone yields the multiplier $2\exp(3(1+\eta)(1+\log 2)R)$. The multiplier from (I) uses our [`cutoff_bound` and `absorb`](RankTwoFiniteImages/Descent.lean#L20-L68) to handle general rows and splitting fields.

The proof uses the following results in the pinned dependency, starting in the `EffectiveGranville` namespace.

1. [`EffectiveGranville/Charts.lean`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Charts.lean#L148-L188) proves `Descent.granville_additive` from `GranvilleStrong`, using `granville_cutoff` above the threshold and nonnegativity of the log radical at or below it. [`EffectiveGranville/Main.lean`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Main.lean#L30-L38) proves `Descent.strong`, discharging that hypothesis.
2. The proof reduces a putative failure via [`normalized_of_ready`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Reduction.lean#L38) and the [Bézout construction for the whole value](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Factorization.lean#L242). [`contradict_labels` in `EffectiveGranville/Assembly.lean`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Assembly.lean#L26) constructs certified probes at unbounded degrees and applies [`EffectiveRoth.impossible` in `EffectiveRoth/Bridge.lean`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveRoth/Bridge.lean#L14-L23).
3. That bridge applies [`probe_obstruction_of_networks`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean#L173) to [`PrimeTransport.networks_exist`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean#L178) in `OAI.NumberTheory.EffectiveVojta.Obstruction`. These are proved results [vendored from OpenAI Math](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/THIRD_PARTY_NOTICES.md). The recursive axiom check for the additive theorem gives only `propext`, `Classical.choice` and `Quot.sound`. No abc or Vojta conjecture is assumed.

For comparison, [`openai/math` at `0a7d702ba7`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L24-L59) separately proves `OAI.NumberTheory.ABC.Effective.effective_abc` and `explicit_abc_bound` with its own cutoff. That endpoint is absent from the vendored subset.

This repository relies on the imported additive theorem for the arithmetic strength of (I). Our contributions are the localized DVR image interpretation, the radical comparison, the transfer to (I) and the following example with an omitted conjugate.

## Omitting a Gaussian conjugate

For $XY(X^2+Y^2)$ at $(a,1)$ with $a$ positive and even, keep $X,Y,X-iY$ and omit $X+iY$. [Gaussian](RankTwoFiniteImages/Gaussian.lean) works over any quadratic number field with $i^2=-1$ and imports no OAI or effective Granville or Roth modules.

For a prime $p\mid a^2+1$, the local calculation shows that $p$ is odd and has two places of local degree one. Exactly one sees $a-i$ vanish modulo the prime. Indeed, with $b=a\bmod p$, the product formula bounds the weight on each sign by $\log(b^2+1)<2\log p$. These weights are integral multiples of $\log p$ and sum to $2\log p$. The primes of $a$ contribute in full. Thus `gaussian_sublist_exact_formula` gives

$$
\mathcal M_{\rm kept}(a,1)=\log\operatorname{rad}(a)+\tfrac12\log\operatorname{rad}(a^2+1).
$$

For any real $B$, take $a$ twice the product of the primes up to an integer $N>\exp(2B)$. Every prime divisor of $a^2+1$ exceeds $N$. Hence the deficit against $\log\operatorname{rad}(a(a^2+1))$ exceeds $B$ (`gaussian_sublist_unbounded_deficit`). This example does not imply that every incomplete list loses an unbounded amount.

## Scope and verification

This development concerns rational points on the full rank-two plane with a supplied splitting. It gives no extension to arbitrary number-field points or general tangent bound. Novelty and priority in the broader Diophantine literature are unknown.

With the pinned Lean 4.35.0 toolchain, run

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The last command needs Lake's supported sandbox environment. The default build runs the [local audit](RankTwoFiniteImagesAudit.lean), which checks the theorem bodies and permitted axioms. [Comparator](comparator.json) checks the five theorem statements in separate environments. The Mathlib-only challenge contains five private specifications for its theorem wrappers. They are absent from the solution. Import [`RankTwoFiniteImages.Solution`](RankTwoFiniteImages/Solution.lean) for the proofs. The module prefix avoids clashes with the Granville package.

**Author and responsible maintainer** — Sigurd Høystad. [Apache-2.0](LICENSE).

Gemini Neon and GPT 6.3 Astra (via ChatGPT and OpenAI Codex) assisted with mathematical exploration, Lean proofs, documentation and verification under Sigurd Høystad’s direction.

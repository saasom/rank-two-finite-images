# Finite images and radicals in rank two

How much of the radical of a binary form can a family of finite modules detect? For a complete normalized splitting of a primitive squarefree form, the loss in logarithmic units is at most the log discriminant of the field. Removing just one conjugate can make the loss unbounded, even over $\mathbb Q(i)$. The comparison also converts an effective radical inequality into a bound for the height of a plane.

## Input and normalization

Write $F(X,Y)=\sum_j f_j X^j Y^{m-j}$ with $f\in\mathbb Z[X]$ primitive and separable over $\mathbb Q$, $m\ge 2$ and $\deg f\in\{m-1,m\}$. This allows a simple factor $Y$. Supply a number field $K$ of degree $d$ and a [`Split`](RankTwoFiniteImages/Defs.lean) witness. It records a nonzero scalar $c$, pairwise nonproportional rows $L_i$ with at least one coefficient equal to one in each row, the polynomial factorization $f=c\prod_i L_i(X,1)$ over $K$, and the corresponding identity for $F$ on all integral pairs. Constructing the splitting field is outside the result.

Take $x=(a,q)\in\mathbb Z^2$ with $n=|F(a,q)|\ne 0$. All logs are natural. Put $N_F=\log\operatorname{rad}(n)$ and $D=\log|\Delta_K|$. The radical counts each prime once. At a finite place $v$ above $p$, write $e_v,f_v$ for ramification index and residue degree. In [Mathlib's normalization](RankTwoFiniteImages/Places.lean), $-\log|p|_v=e_v f_v\log p$. Define

$$
u_{iv}=\log\|L_i\|_v-\log|L_i(x)|_v,\qquad
\mathcal M(x)=\frac1d\sum_{p\mid n}\sum_{v\mid p}
\min\{\max_i u_{iv},e_v f_v\log p\}.
$$

The norm is the sup norm. For a retained sublist we use the same prime support of the full value. The [comparison statements](RankTwoFiniteImages/Challenge.lean) give the precise scope of the twelve theorems below.

## 1. Local images and the radical

$$
0\le N_F-\mathcal M(x)\le D.
$$

* [`normalized_sum`](RankTwoFiniteImages/Gauss.lean) proves $\sum_i u_{iv}/(e_v f_v)=\operatorname{ord}_p(n)\log p$ by multiplicativity of the Gauss norm and primitivity. All contacts are nonnegative. They vanish off the prime support of $n$.
* [`actual_maximum`](RankTwoFiniteImages/Module.lean) identifies each clipped term with the log of the largest image cardinality among linear maps $R/\mathfrak m^\ell\to R/\mathfrak m^{e_v}$. Here $R$ is the localization of the ring of integers at $v$, $\mathfrak m$ its maximal ideal and $\ell=\max_i u_{iv}/(f_v\log p)$. Discreteness makes the floor in `localLength` exact. Applying [`FiniteImages.dvr_maximum_image`](https://github.com/saasom/heights-from-finite-images/blob/9db52e082a81acf1f6d16e511d6d8b69772f2834/FiniteImages/Local.lean) with one cyclic block gives attainment.
* For coprime $a,q$, `denominator_kernel` and `present_source` in the same module identify the source. The map from $\mathcal O_K^2$ takes $y$ to $ay_2-qy_1$ modulo the prime power, followed by localization. Bézout gives surjectivity. The kernel consists exactly of vectors with every $L_i(y)/L_i(x)$ integral at $v$.
* [`recovery_iff`](RankTwoFiniteImages/Boundary.lean) applies to any nonempty list with nonzero evaluations. For $p\nmid\Delta_K$, the sum of clipped terms above $p$ divided by $d$ equals $\log p$ exactly when every place above $p$ has a positive contact. There a single positive contact reaches the cap. Distinct rows may collide.
* [`rank2_finite_image_radical_comparison`](RankTwoFiniteImages/Radical.lean) sums the bounds for a complete splitting. The product formula makes the normalized sum of caps equal to $\log p$. Only primes dividing the discriminant can lose anything. This comparison needs no coprimality.

## 2. Recovering the point from two minors

Assume $a,q$ are coprime. Put $h(x)=\log\max(|a|,|q|)$, let $h_L$ be the largest absolute logarithmic projective row height, and let $g$ be the Plücker height of the column plane of the matrix with rows $L_i/L_i(x)$. Heights sum local log sup norms with real and complex multiplicities one and two, then divide by $d$.

[Clearing denominators](RankTwoFiniteImages/Plucker.lean) gives coordinates $\det(L_i,L_j)\prod_{k\ne i,j}L_k(x)$ for $i\ne j$ and the bound $g\le(m-2)h(x)+mh_L+(m-1)\log 2$. Conversely, for $m\ge3$, [`inverse_three`](RankTwoFiniteImages/Inversion.lean) proves

$$
h(x)\le g+3h_L+2\log 2.
$$

Cramer's rule recovers a common nonzero multiple of both input coordinates from two minors sharing a row. Each local bound uses those same three rows and two triangle factors. The product formula removes the common scalar. With just two rows, $g=0$.

## 3. The intrinsic inequality (I)

For every real $\eta>0$, [`rank2_intrinsic_finite_image_inequality`](RankTwoFiniteImages/Descent.lean) proves unconditionally on the stated domain

$$
g\le (1+\eta)\mathcal M(x)+C(m,\eta)(1+h_L+D). \tag{I}
$$

Put $\varepsilon=\eta/(1+\eta)$ and $T=$ `tower m ⌈1/ε⌉₊` as defined in [Defs](RankTwoFiniteImages/Defs.lean). The exact coefficient is

$$
C(m,\eta)=(1+\eta)\bigl(8+2m+m(1+2m)T\bigr).
$$

For $m\ge3$, [`coefficient_bound`](RankTwoFiniteImages/Coefficients.lean) combines the archimedean coefficient sum estimate and finite Gauss norms to give $A=1+\log\sum_j|f_j|\le 1+m(h_L+\log 2)$. The imported [`EffectiveGranville.effective_granville_additive`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Solution.lean) gives $(m-2-\varepsilon)h(x)<N_F+m A R$ at every height. Here $R$ is its [Granville cutoff](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Statement.lean) at the same parameters. The lemma `cutoff_bound` propagates $\exp(1)<3$ through the ceilings to prove $R\le T$. After rounding the reciprocal tolerance the majorant uses only natural-number arithmetic. Its size makes numerical evaluation impractical.

The proof uses the coefficient-five corollary `plucker_inverse` of the sharper inversion to absorb $\varepsilon h(x)$ into the bound for $g$. The two-row case follows separately from $g=0$. The descent uses the explicit clipped sum. Its interpretation as maximum images is proved separately in [Module](RankTwoFiniteImages/Module.lean). The Granville proof transitively uses OAI modules. No conjectural inequality is assumed.

## 4. Omitting a Gaussian conjugate

For $XY(X^2+Y^2)$ at $(a,1)$ with $a$ positive and even, keep $X,Y,X-iY$ and omit $X+iY$. [Gaussian](RankTwoFiniteImages/Gaussian.lean) works over any quadratic number field with $i^2=-1$ and imports no OAI or effective Granville or Roth modules.

For a prime $p\mid a^2+1$, `gaussian_split` proves that $p$ is odd and has two places of local degree one. Exactly one sees $a-i$ vanish modulo the prime. Indeed, with $b=a\bmod p$, the product formula bounds the weight on each sign by $\log(b^2+1)<2\log p$. These weights are integral multiples of $\log p$ and sum to $2\log p$. The primes of $a$ contribute in full. Thus `gaussian_sublist_exact_formula` gives

$$
\mathcal M_{\rm kept}(a,1)=\log\operatorname{rad}(a)+\tfrac12\log\operatorname{rad}(a^2+1).
$$

For any real $B$, take $a$ twice the product of the primes up to an integer $N>\exp(2B)$. Every prime divisor of $a^2+1$ exceeds $N$. Hence the deficit against $\log\operatorname{rad}(a(a^2+1))$ exceeds $B$ (`gaussian_sublist_unbounded_deficit`). This example does not imply that every incomplete list loses an unbounded amount.

## Scope and verification

This development concerns rational points on the full rank-two plane with a supplied splitting. It gives no extension to arbitrary number-field points or general tangent bound. [Granville's 1998 paper](https://doi.org/10.1155/S1073792898000592) supplies background on polynomial values and binary forms under abc. The two cited Lean developments supply proved inputs. The bridge and omitted-conjugate calculation are presented here. Novelty and priority in the broader Diophantine literature are unknown.

With the pinned Lean 4.35.0 toolchain, run

```sh
lake exe cache get
lake --wfail build
lake comparator
```

The last command needs Lake's supported sandbox environment. The default build runs the [local audit](RankTwoFiniteImagesAudit.lean), which checks the theorem bodies and permitted axioms. [Comparator](comparator.json) checks the twelve theorem statements in separate environments. The Mathlib-only challenge contains twelve private specifications for its theorem wrappers. They are absent from the solution. Import [`RankTwoFiniteImages.Solution`](RankTwoFiniteImages/Solution.lean) for the proofs. The module prefix avoids clashes with the Granville package.

**Author and responsible maintainer** — Sigurd Høystad. [Apache-2.0](LICENSE).

Gemini Neon and GPT 6.3 Astra (via ChatGPT and OpenAI Codex) assisted with mathematical exploration, Lean proofs, documentation and verification under Sigurd Høystad’s direction.

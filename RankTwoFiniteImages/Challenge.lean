module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-! Rank two with the product-formula normalization of finite places.
This file is solely a statement fixture. Private postulates below record the
requested propositions. Lake compares the types of the public theorem wrappers
against the independently proved Solution module. No proof imports this file. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Polynomial Real Finset
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

/-- Evaluation of a row on a rational representative. -/
def ev (r : K × K) (a q : ℤ) := r.1 * a + r.2 * q
/-- Alternating minor of two rows. -/
def wedge (r s : K × K) := r.1 * s.2 - r.2 * s.1
/-- Degree-m homogenization, allowing a factor at infinity. -/
def value (f : ℤ[X]) (m : ℕ) (a q : ℤ) :=
  ∑ i ∈ f.support, f.coeff i * a^i * q^(m-i)
/-- A complete splitting, recorded in the affine chart and on integral representatives.
One coefficient per row is scaled to one. Distinctness includes the row Y. -/
def Split (f : ℤ[X]) (L : Fin m → K × K) (c : K) : Prop :=
  f.IsPrimitive ∧ (f.map (Int.castRingHom ℚ)).Separable ∧
  f.natDegree ≤ m ∧ m ≤ f.natDegree + 1 ∧ 2 ≤ m ∧ c ≠ 0 ∧
  (∀ i, (L i).1 = 1 ∨ (L i).2 = 1) ∧
  (∀ i j, i ≠ j → wedge (L i) (L j) ≠ 0) ∧
  f.map (Int.castRingHom K) = C c * ∏ i, (C (L i).1 * X + C (L i).2) ∧
  (∀ a q : ℤ, (value f m a q : K) = c * ∏ i, ev (L i) a q)
/-- Log of the squarefree kernel of a positive integer. -/
def logRad (n : ℕ) := log (∏ p ∈ n.primeFactors, p : ℕ)
/-- Log absolute discriminant. -/
def disc (K : Type) [Field K] [NumberField K] := log ((discr K).natAbs : ℝ)
/-- Sup norm of a row. -/
def size (v : AbsoluteValue K ℝ) (r : K × K) := max (v r.1) (v r.2)
/-- Places dividing p. Mathlib raises the p-normalized absolute value to the local degree. -/
def above (K : Type) [Field K] [NumberField K] (p : ℕ) : Finset (FinitePlace K) :=
  if h : p = 0 then ∅ else
    (FinitePlace.hasFiniteMulSupport (K := K) (Nat.cast_ne_zero.mpr h)).toFinset
/-- Local log contact multiplied by local degree. -/
def contact (v : FinitePlace K) (r : K × K) (a q : ℤ) :=
  log (size v.val r) - log (v (ev r a q))
/-- Log maximum image at a place, with descending target lengths (e,0).
The cap is minus log of the absolute value of p in Mathlib's normalization. -/
def clip [NeZero m] (L : Fin m → K × K) (a q : ℤ) (p : ℕ) (v : FinitePlace K) :=
  min (univ.sup' univ_nonempty fun i => contact v (L i) a q) (-log (v p))
/-- Sum of local log maximum images divided by the absolute degree.
The primes of n must cover the denominator support. -/
def cost [NeZero m] (L : Fin m → K × K) (a q : ℤ) (n : ℕ) :=
  (∑ p ∈ n.primeFactors, ∑ v ∈ above K p, clip L a q p v) / Module.finrank ℚ K
/-- Degree-normalized sum of local terms with archimedean multiplicities. -/
def total (D : AbsoluteValue K ℝ → ℝ) :=
  ((∑ w : InfinitePlace K, (w.mult : ℝ) * D w.val) +
    ∑ᶠ v : FinitePlace K, D v.val) / Module.finrank ℚ K
/-- Maximum absolute projective row height. -/
def rowHeight [NeZero m] (L : Fin m → K × K) :=
  univ.sup' univ_nonempty fun i => total fun v => log (size v (L i))
/-- Plücker coordinate of the evaluation-normalized frame after clearing all denominators. -/
def minor (L : Fin m → K × K) (a q : ℤ) (ij : Fin m × Fin m) :=
  wedge (L ij.1) (L ij.2) * ∏ k ∈ (univ.erase ij.1).erase ij.2, ev (L k) a q
/-- Absolute logarithmic Plücker height, using all ordered minors. -/
def plane [NeZero m] (L : Fin m → K × K) (a q : ℤ) :=
  total fun v => log (univ.sup' univ_nonempty fun ij => v (minor L a q ij))
/-- Retain X,Y,X−iY in a quadratic field containing i. -/
def gaussianCost (i : K) (a : ℕ) :=
  cost ![((1,0) : K × K), (0,1), (1,-i)] a 1 (a * (a^2 + 1))
/-- Integer upper bound for the Granville multiplier, with reciprocal tolerance rounded up. -/
def tower (m t : ℕ) : ℕ :=
  let s := 2^(10^10 * m * (10^4 * t))
  let S := (2^(2^(s^2)))^200
  let k := 2^(2 * 3^(3^(3^S)))
  3^(3^((k^2)^2 * 3^k))
/-- Effective coefficient of the field and row budget. -/
def constant (m : ℕ) (η : ℝ) :=
  (1 + η) * (8 + 2*(m : ℝ) + m * (1 + 2*(m : ℝ)) * tower m ⌈1 / (η / (1+η))⌉₊)

open IsLocalRing
/-- Logarithm of the size of the residue field. -/
def step (v : FinitePlace K) := log (v.maximalIdeal.asIdeal.absNorm : ℝ)
/-- Local elementary divisor length, in powers of the maximal ideal. -/
def localLength [NeZero m] (L : Fin m → K × K) (a q : ℤ) (v : FinitePlace K) :=
  ⌊(univ.sup' univ_nonempty fun i => contact v (L i) a q) / step v⌋₊

/-- Determinant of the input and a test vector. -/
def transverse (a q : ℤ) (y : 𝓞 K × 𝓞 K) : 𝓞 K := a*y.2 - q*y.1
/-- The ring of integers localized at the prime of v. -/
abbrev DVR (v : FinitePlace K) := Localization.AtPrime v.maximalIdeal.asIdeal
/-- Cyclic local block of length n. -/
abbrev cyclic (v : FinitePlace K) (n : ℕ) := DVR v ⧸ maximalIdeal (DVR v) ^ n
/-- Ramification index over the rational prime. -/
def ram (v : FinitePlace K) := v.maximalIdeal.asIdeal.ramificationIdx ℤ
/-- Residue degree over the rational prime. -/
def res (v : FinitePlace K) := v.maximalIdeal.asIdeal.inertiaDeg ℤ
/-- Sum of absolute coefficients in the affine chart. -/
def coeffSum (f : ℤ[X]) := ∑ i ∈ f.support, |(f.coeff i:ℝ)|
/-- Logarithmic height of a reduced integer pair. -/
def H (a q : ℤ) := log (max |(a:ℝ)| |(q:ℝ)|)

private axiom goal_rank2_finite_image_radical_comparison {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}
    (s : Split f L c)
    (hx : value f m a q ≠ 0) :
    0 ≤ logRad (value f m a q).natAbs - cost L a q (value f m a q).natAbs ∧
    logRad (value f m a q).natAbs - cost L a q (value f m a q).natAbs ≤ disc K
/-- The complete list loses at most the log discriminant, even without coprimality. -/
theorem rank2_finite_image_radical_comparison {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}
    (s : Split f L c)
    (hx : value f m a q ≠ 0) :
    0 ≤ logRad (value f m a q).natAbs - cost L a q (value f m a q).natAbs ∧
    logRad (value f m a q).natAbs - cost L a q (value f m a q).natAbs ≤ disc K :=
  goal_rank2_finite_image_radical_comparison s hx

private axiom goal_rank2_intrinsic_finite_image_inequality {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}
    (s : Split f L c) (hc : IsCoprime a q)
    (hx : value f m a q ≠ 0) (η : ℝ) (hη : 0 < η) :
    plane L a q ≤ (1+η) * cost L a q (value f m a q).natAbs +
      constant m η * (1 + rowHeight L + disc K)
/-- Inequality (I) on the full plane at a reduced rational point, for every η > 0. -/
theorem rank2_intrinsic_finite_image_inequality {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}
    (s : Split f L c) (hc : IsCoprime a q)
    (hx : value f m a q ≠ 0) (η : ℝ) (hη : 0 < η) :
    plane L a q ≤ (1+η) * cost L a q (value f m a q).natAbs +
      constant m η * (1 + rowHeight L + disc K) :=
  goal_rank2_intrinsic_finite_image_inequality s hc hx η hη

private axiom goal_gaussian_sublist_exact_formula {K : Type} [Field K] [NumberField K] {i : K} {a : ℕ}
    (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (ha : 0 < a) (he : Even a) :
    gaussianCost i a = logRad a + 1/2 * logRad (a^2+1)
/-- Dropping X + iY keeps exactly half the radical contribution from a² + 1. -/
theorem gaussian_sublist_exact_formula {K : Type} [Field K] [NumberField K] {i : K} {a : ℕ}
    (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (ha : 0 < a) (he : Even a) :
    gaussianCost i a = logRad a + 1/2 * logRad (a^2+1) :=
  goal_gaussian_sublist_exact_formula hi hK ha he

private axiom goal_gaussian_sublist_unbounded_deficit {K : Type} [Field K] [NumberField K] {i : K}
    (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (M : ℝ) : ∃ a : ℕ, 0 < a ∧ Even a ∧
      logRad (a*(a^2+1)) - gaussianCost i a > M
/-- The loss against the radical of the full value exceeds every real bound. -/
theorem gaussian_sublist_unbounded_deficit {K : Type} [Field K] [NumberField K] {i : K}
    (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (M : ℝ) : ∃ a : ℕ, 0 < a ∧ Even a ∧
      logRad (a*(a^2+1)) - gaussianCost i a > M :=
  goal_gaussian_sublist_unbounded_deficit hi hK M

private axiom goal_actual_maximum {K : Type} [Field K] [NumberField K] {m p : ℕ} [NeZero m]
    {L : Fin m → K × K} {a q : ℤ} {v : FinitePlace K}
    (hp : p.Prime) (hv : v ∈ above K p) (he : ∀ i, ev (L i) a q ≠ 0) :
    ∃ N : ℕ, IsGreatest (Set.range fun g :
      cyclic v (localLength L a q v) →ₗ[DVR v] cyclic v (ram v) => Nat.card (LinearMap.range g)) N ∧
      clip L a q p v = log N
/-- The clipped contact is the logarithm of an attained maximum image size. -/
theorem actual_maximum {K : Type} [Field K] [NumberField K] {m p : ℕ} [NeZero m]
    {L : Fin m → K × K} {a q : ℤ} {v : FinitePlace K}
    (hp : p.Prime) (hv : v ∈ above K p) (he : ∀ i, ev (L i) a q ≠ 0) :
    ∃ N : ℕ, IsGreatest (Set.range fun g :
      cyclic v (localLength L a q v) →ₗ[DVR v] cyclic v (ram v) => Nat.card (LinearMap.range g)) N ∧
      clip L a q p v = log N :=
  goal_actual_maximum hp hv he

private axiom goal_denominator_kernel {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {a q : ℤ}
    (hc : IsCoprime a q) (he : ∀ i, ev (L i) a q ≠ 0)
    (v : FinitePlace K) (y : 𝓞 K × 𝓞 K) :
    (∀ i, v ((L i).1 * (y.1:K) + (L i).2 * (y.2:K)) ≤ v (ev (L i) a q)) ↔
    transverse a q y ∈ v.maximalIdeal.asIdeal ^ localLength L a q v
/-- All normalized evaluations are integral at v exactly on a determinant congruence. -/
theorem denominator_kernel {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {a q : ℤ}
    (hc : IsCoprime a q) (he : ∀ i, ev (L i) a q ≠ 0)
    (v : FinitePlace K) (y : 𝓞 K × 𝓞 K) :
    (∀ i, v ((L i).1 * (y.1:K) + (L i).2 * (y.2:K)) ≤ v (ev (L i) a q)) ↔
    transverse a q y ∈ v.maximalIdeal.asIdeal ^ localLength L a q v :=
  goal_denominator_kernel hc he v y

private axiom goal_recovery_iff {K : Type} [Field K] [NumberField K] {m p : ℕ} [NeZero m]
    {L : Fin m → K × K} {a q : ℤ}
    (hp : p.Prime) (hd : ¬ p ∣ (discr K).natAbs)
    (he : ∀ i, ev (L i) a q ≠ 0) :
    (∑ v ∈ above K p, clip L a q p v) / Module.finrank ℚ K = log p ↔
    ∀ v ∈ above K p, ∃ i, 0 < contact v (L i) a q
/-- Away from the discriminant a retained list recovers log p exactly by covering all places. -/
theorem recovery_iff {K : Type} [Field K] [NumberField K] {m p : ℕ} [NeZero m]
    {L : Fin m → K × K} {a q : ℤ}
    (hp : p.Prime) (hd : ¬ p ∣ (discr K).natAbs)
    (he : ∀ i, ev (L i) a q ≠ 0) :
    (∑ v ∈ above K p, clip L a q p v) / Module.finrank ℚ K = log p ↔
    ∀ v ∈ above K p, ∃ i, 0 < contact v (L i) a q :=
  goal_recovery_iff hp hd he

private axiom goal_inverse_three {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}
    (s : Split f L c) (hx : value f m a q ≠ 0) (hc : IsCoprime a q)
    (hm : 3 ≤ m) : H a q ≤ plane L a q + 3*rowHeight L + 2*log 2
/-- Three distinct rows recover the height of the input with row coefficient three. -/
theorem inverse_three {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}
    (s : Split f L c) (hx : value f m a q ≠ 0) (hc : IsCoprime a q)
    (hm : 3 ≤ m) : H a q ≤ plane L a q + 3*rowHeight L + 2*log 2 :=
  goal_inverse_three s hx hc hm

private axiom goal_coefficient_bound {K : Type} [Field K] {m : ℕ}
    {L : Fin m → K × K} {c : K} {f : ℤ[X]} [NumberField K] [NeZero m]
    (s : Split f L c) :
    1 + log (coeffSum f) ≤ 1 + m * (rowHeight L + log 2)
/-- The largest row height controls the logarithmic coefficient budget. -/
theorem coefficient_bound {K : Type} [Field K] {m : ℕ}
    {L : Fin m → K × K} {c : K} {f : ℤ[X]} [NumberField K] [NeZero m]
    (s : Split f L c) :
    1 + log (coeffSum f) ≤ 1 + m * (rowHeight L + log 2) :=
  goal_coefficient_bound s

private axiom goal_present_source {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {a q : ℤ}
    (hc : IsCoprime a q) (he : ∀ i, ev (L i) a q ≠ 0)
    (v : FinitePlace K) :
    ∃ φ : (𝓞 K × 𝓞 K) →ₗ[𝓞 K] cyclic v (localLength L a q v),
      Function.Surjective φ ∧ ∀ y, φ y = 0 ↔
        ∀ i, v ((L i).1 * (y.1:K) + (L i).2 * (y.2:K)) ≤ v (ev (L i) a q)
/-- The test lattice surjects onto the local source with the stated integrality kernel. -/
theorem present_source {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {L : Fin m → K × K} {a q : ℤ}
    (hc : IsCoprime a q) (he : ∀ i, ev (L i) a q ≠ 0)
    (v : FinitePlace K) :
    ∃ φ : (𝓞 K × 𝓞 K) →ₗ[𝓞 K] cyclic v (localLength L a q v),
      Function.Surjective φ ∧ ∀ y, φ y = 0 ↔
        ∀ i, v ((L i).1 * (y.1:K) + (L i).2 * (y.2:K)) ≤ v (ev (L i) a q) :=
  goal_present_source hc he v

private axiom goal_gaussian_split {K : Type} [Field K] [NumberField K] {i : K} {p a : ℕ}
    (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (ha : Even a) (hp : p.Prime) (hd : p ∣ a^2+1) :
    p ≠ 2 ∧ (above K p).card = 2 ∧
      (∀ v ∈ above K p, ram v * res v = 1) ∧
      ((above K p).filter fun v => v (a-i) < 1).card = 1
/-- At an odd divisor prime of a² + 1 the two degree-one places separate the signs. -/
theorem gaussian_split {K : Type} [Field K] [NumberField K] {i : K} {p a : ℕ}
    (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (ha : Even a) (hp : p.Prime) (hd : p ∣ a^2+1) :
    p ≠ 2 ∧ (above K p).card = 2 ∧
      (∀ v ∈ above K p, ram v * res v = 1) ∧
      ((above K p).filter fun v => v (a-i) < 1).card = 1 :=
  goal_gaussian_split hi hK ha hp hd

private axiom goal_normalized_sum {K : Type} [Field K] [NumberField K] {m p : ℕ}
    {v : FinitePlace K} {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}
    (s : Split f L c) (hx : value f m a q ≠ 0)
    (hp : p.Prime) (hv : v ∈ above K p) :
    ∑ i, contact v (L i) a q / ((ram v : ℝ) * res v) =
      (value f m a q).natAbs.factorization p * log p
/-- Contacts divided by local degree add to the full p-adic valuation times log p. -/
theorem normalized_sum {K : Type} [Field K] [NumberField K] {m p : ℕ}
    {v : FinitePlace K} {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}
    (s : Split f L c) (hx : value f m a q ≠ 0)
    (hp : p.Prime) (hv : v ∈ above K p) :
    ∑ i, contact v (L i) a q / ((ram v : ℝ) * res v) =
      (value f m a q).natAbs.factorization p * log p :=
  goal_normalized_sum s hx hp hv

end RankTwoFiniteImages

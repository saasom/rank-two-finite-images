module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-! Rank two with the product-formula normalization of finite places. -/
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
/-- Logarithm of the size of the residue field. -/
def step (v : FinitePlace K) := log (v.maximalIdeal.asIdeal.absNorm : ℝ)
/-- Local elementary divisor length, in powers of the maximal ideal. -/
def localLength [NeZero m] (L : Fin m → K × K) (a q : ℤ) (v : FinitePlace K) :=
  ⌊(univ.sup' univ_nonempty fun i => contact v (L i) a q) / step v⌋₊

end RankTwoFiniteImages

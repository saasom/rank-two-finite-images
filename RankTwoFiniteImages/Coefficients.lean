module
public import RankTwoFiniteImages.Heights
/-! The archimedean coefficient sum and the finite Gauss norm have the same
multiplicative upper bound apart from one factor two per row. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Real Finset Polynomial
variable {K : Type} [Field K] {m : ℕ} {L : Fin m → K × K} {c : K} {f : ℤ[X]}

/-- Sum of the v-absolute values of the polynomial coefficients. -/
def lengthAt (v : AbsoluteValue K ℝ) (P : K[X]) := P.sum (fun _ b => v b)
/-- Sum of absolute coefficients in the integral affine chart. -/
def coeffSum (f : ℤ[X]) := ∑ i ∈ f.support, |(f.coeff i:ℝ)|

theorem length_range (v : AbsoluteValue K ℝ) {P : K[X]} {n : ℕ} (h : P.natDegree < n) :
    lengthAt v P = ∑ i ∈ range n, v (P.coeff i) :=
  P.sum_over_range' (f := fun _ b => v b) (fun _ => map_zero _) n h

theorem length_add (v : AbsoluteValue K ℝ) (P Q : K[X]) :
    lengthAt v (P+Q) ≤ lengthAt v P + lengthAt v Q := by
  let n := max P.natDegree Q.natDegree + 1
  rw [length_range v (show (P+Q).natDegree < n from Nat.lt_succ_of_le (natDegree_add_le ..)),
    length_range v (show P.natDegree < n from Nat.lt_succ_of_le (le_max_left ..)),
    length_range v (show Q.natDegree < n from Nat.lt_succ_of_le (le_max_right ..)),
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact v.add_le _ _

theorem length_const (v : AbsoluteValue K ℝ) (b : K) (P : K[X]) :
    lengthAt v (C b * P) = v b * lengthAt v P := by
  rw [length_range v (Nat.lt_succ_of_le (natDegree_C_mul_le b P)),
    length_range v (Nat.lt_succ_self _),mul_sum]
  simp only [coeff_C_mul,map_mul]

theorem length_X (v : AbsoluteValue K ℝ) (P : K[X]) :
    lengthAt v (P * X) = lengthAt v P := by
  have hn := natDegree_mul_le (p := P) (q := X)
  rw [natDegree_X] at hn
  rw [length_range v (Nat.lt_succ_of_le hn),length_range v (Nat.lt_succ_self _),sum_range_succ']
  simp [coeff_mul_X]

theorem length_bound (v : AbsoluteValue K ℝ) (L : Fin m → K × K) (s : Finset (Fin m)) :
    lengthAt v (∏ i ∈ s, (C (L i).1 * X + C (L i).2)) ≤ ∏ i ∈ s, 2 * size v (L i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,← C_1 (R := K),lengthAt,sum_C_index (f := fun _ x => v x) (map_zero v),map_one]
  | @insert i s h ih =>
    rw [prod_insert h, prod_insert h, add_mul,mul_right_comm (C (L i).1) X]
    apply (length_add ..).trans
    rw [length_X,length_const,length_const,← add_mul]
    refine mul_le_mul ?_ ih (sum_nonneg fun _ _ => v.nonneg _)
      (mul_nonneg (by norm_num) ((v.nonneg _).trans (le_max_left ..)))
    unfold size
    linarith [le_max_left (v (L i).1) (v (L i).2),le_max_right (v (L i).1) (v (L i).2)]

theorem coeff_pos (hf : f.IsPrimitive) : 0 < coeffSum f := by
  have h := support_nonempty.mpr hf.ne_zero
  exact sum_pos (fun i hi => abs_pos.mpr (Int.cast_ne_zero.mpr (mem_support_iff.mp hi))) h

variable [NumberField K] [NeZero m]
omit [NeZero m] in
theorem arch_coeff (s : Split f L c) (w : InfinitePlace K) :
    log (coeffSum f) ≤ log (w.val c) + (∑ i, log (size w.val (L i))) + (m:ℝ)*log 2 := by
  have e : coeffSum f = lengthAt w.val (f.map (Int.castRingHom K)) := by
    rw [lengthAt, sum_def, support_map_of_injective _ (show Function.Injective (Int.castRingHom K)
      from Int.cast_injective)]
    simp only [coeffSum, coeff_map, Int.coe_castRingHom, ← InfinitePlace.coe_apply,
      InfinitePlace.map_intCast, Int.norm_eq_abs]
  have h : coeffSum f ≤ w.val c * ∏ i, 2 * size w.val (L i) := by
    rw [e,s.2.2.2.2.2.2.2.2.1,length_const]
    exact mul_le_mul_of_nonneg_left (length_bound ..) (w.val.nonneg _)
  have hp i := (zero_lt_one.trans_le (size_one w.val (s.2.2.2.2.2.2.1 i))).ne'
  have h2 : (2:ℝ) ≠ 0 := by norm_num
  apply (log_le_log (coeff_pos s.1) h).trans
  rw [log_mul (w.val.pos_iff.mpr s.2.2.2.2.2.1).ne'
    (prod_ne_zero_iff.mpr fun i _ => mul_ne_zero h2 (hp i)),
    log_prod (fun i _ => mul_ne_zero h2 (hp i))]
  simp only [log_mul h2 (hp _),sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem coefficient_bound (s : Split f L c) :
    1 + log (coeffSum f) ≤ 1 + m * (rowHeight L + log 2) := by
  let D (t : ℝ) := if t = 1 then 0 else log (coeffSum f)
  have hi := Mass.arch K (A := D) (by simp [D])
  have hu := ((Mass.scalar s.2.2.2.2.2.1).add (rows_mass s)).add
    ((Mass.arch K (A := log) log_one).scale m)
  have h := hi.le hu (fun w => by simpa [D] using arch_coeff s w) (by
    intro v
    have e := congrArg log (gauss s v)
    have hp i := (zero_lt_one.trans_le (size_one v.val (s.2.2.2.2.2.2.1 i))).ne'
    rw [FinitePlace.coe_apply, log_mul (v.val.pos_iff.mpr s.2.2.2.2.2.1).ne' (prod_ne_zero_iff.mpr fun i _ => hp i),
      log_prod (fun i _ => hp i),log_one] at e
    simp [D, e])
  norm_num [D] at h
  linarith [rows_bound L]
end RankTwoFiniteImages

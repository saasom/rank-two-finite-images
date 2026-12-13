module
public import RankTwoFiniteImages.Radical
/-! Sum local estimates on sufficiently large finite sets. The second argument of
a local expression is the triangle constant, 2 at infinity and 1 elsewhere. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Real Finset Filter Polynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}

/-- Every sufficiently large finite set of finite places gives the same weighted sum,
equal to the absolute degree times x. The triangle factors are 2 at infinity and 1 elsewhere. -/
def Mass (D : AbsoluteValue K ℝ → ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᶠ s : Finset (FinitePlace K) in atTop,
    (∑ w : InfinitePlace K, (w.mult:ℝ) * D w.val 2) + (∑ v ∈ s, D v.val 1) =
      Module.finrank ℚ K * x

namespace Mass
variable {D E : AbsoluteValue K ℝ → ℝ → ℝ} {x y : ℝ}

theorem add (h : Mass D x) (k : Mass E y) :
    Mass (fun v t => D v t + E v t) (x+y) := by
  filter_upwards [h,k] with s hs ks
  simp only [mul_add, sum_add_distrib]
  linarith

theorem scale (h : Mass D x) (b : ℝ) : Mass (fun v t => b * D v t) (b*x) := by
  filter_upwards [h] with s hs
  simp only [mul_left_comm (↑(InfinitePlace.mult _)) b, ← mul_sum]
  linear_combination b * hs

theorem sum {ι : Type} [Fintype ι] {A : ι → AbsoluteValue K ℝ → ℝ → ℝ} {u : ι → ℝ}
    (h : ∀ i, Mass (A i) (u i)) : Mass (fun v t => ∑ i, A i v t) (∑ i, u i) := by
  filter_upwards [eventually_all.mpr h] with s hs
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := s), ← sum_add_distrib]
  exact sum_congr rfl fun i _ => hs i

theorem le (h : Mass D x) (k : Mass E y)
    (ha : ∀ w : InfinitePlace K, D w.val 2 ≤ E w.val 2)
    (hf : ∀ v : FinitePlace K, D v.val 1 ≤ E v.val 1) : x ≤ y := by
  obtain ⟨s,hs,ks⟩ := (Filter.Eventually.and h k).exists
  apply le_of_mul_le_mul_left _ (deg_pos K)
  rw [← hs, ← ks]
  exact add_le_add (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ha w) (Nat.cast_nonneg _))
    (sum_le_sum fun v _ => hf v)

theorem arch (K : Type) [Field K] [NumberField K] {A : ℝ → ℝ} (h : A 1 = 0) :
    Mass (K := K) (fun _ t => A t) (A 2) := by
  filter_upwards with s
  simp only [h, sum_const_zero, add_zero, ← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem scalar {z : K} (h : z ≠ 0) : Mass (fun v _ => log (v z)) 0 := by
  filter_upwards [eventually_ge_atTop (FinitePlace.hasFiniteMulSupport h).toFinset] with s hs
  have e := product_logs h (s := s) (fun v hv => hs ((Set.Finite.mem_toFinset _).mpr hv))
  rw [sum_neg_distrib] at e
  simp only [← InfinitePlace.coe_apply, ← FinitePlace.coe_apply, e, neg_add_cancel, mul_zero]

theorem of_total {D : AbsoluteValue K ℝ → ℝ}
    (h : ∀ᶠ v : FinitePlace K in cofinite, D v.val = 0) : Mass (fun v _ => D v) (total D) := by
  have ht : (Function.support fun v : FinitePlace K => D v.val).Finite := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop ht.toFinset] with s hs
  rw [total, mul_div_cancel₀ _ (deg_pos K).ne',
    finsum_eq_sum_of_support_subset _ (s := s) (fun _ hv => hs ((Set.Finite.mem_toFinset _).mpr hv))]

end Mass

theorem eventually_unit (z : K) : ∀ᶠ v : FinitePlace K in cofinite, v.val z = 0 ∨ v.val z = 1 := by
  by_cases h : z = 0
  · simp [h]
  have H : ∀ᶠ v : FinitePlace K in cofinite, v z = 1 :=
    eventually_cofinite.mpr (FinitePlace.hasFiniteMulSupport h)
  exact H.mono fun _ hv => Or.inr hv

/-- Logarithmic height of a reduced integral representative. -/
def H (a q : ℤ) := log (max |(a:ℝ)| |(q:ℝ)|)
/-- The pair (a,q) viewed in K². -/
def point (K : Type) [Field K] (a q : ℤ) : K × K := (a,q)

theorem point_unit (hc : IsCoprime a q) (v : FinitePlace K) :
    size v.val (point K a q) = 1 := by
  refine le_antisymm (max_le (int_le v a) (int_le v q)) (le_of_not_gt fun h => ?_)
  obtain ⟨p,hp,hv⟩ := base_prime v
  have hh : max (v a) (v q) < 1 := h
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hc.isUnit_of_dvd'
    ((small_iff hp hv a).mp (max_lt_iff.mp hh).1) ((small_iff hp hv q).mp (max_lt_iff.mp hh).2))

theorem point_mass (K : Type) [Field K] [NumberField K] (hc : IsCoprime a q) :
    Mass (fun v _ => log (size v (point K a q))) (H a q) := by
  filter_upwards with s
  have h (w : InfinitePlace K) : log (size w.val (point K a q)) = H a q := by
    simp only [H,size,point,← InfinitePlace.coe_apply,InfinitePlace.map_intCast,Int.norm_eq_abs]
  simp only [point_unit hc, log_one, sum_const_zero, add_zero, h, ← sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq]

omit [NeZero m] in
theorem row_mass (s : Split f L c) (i : Fin m) :
    Mass (fun v _ => log (size v (L i))) (total fun v => log (size v (L i))) := by
  apply Mass.of_total
  filter_upwards [eventually_unit (L i).1,eventually_unit (L i).2] with v h k
  have h1 := size_one v.val (s.2.2.2.2.2.2.1 i)
  rw [le_antisymm (show size v.val (L i) ≤ 1 from max_le (by rcases h with h|h <;> simp [h])
    (by rcases k with k|k <;> simp [k])) h1, log_one]

theorem row_nn (s : Split f L c) : 0 ≤ rowHeight L := by
  have hz : Mass (K := K) (fun _ _ => 0) 0 := Mass.arch K (A := fun _ => 0) rfl
  have hh (v : AbsoluteValue K ℝ) := log_nonneg (size_one v (s.2.2.2.2.2.2.1 0))
  exact (hz.le (row_mass s 0) (fun w => hh _) (fun w => hh _)).trans
    (le_sup' (fun i => total fun v => log (size v (L i))) (mem_univ 0))

omit [NeZero m] in
theorem rows_mass (s : Split f L c) :
    Mass (fun v _ => ∑ i, log (size v (L i))) (∑ i, total fun v => log (size v (L i))) :=
  Mass.sum (A := fun i v _ => log (size v (L i))) (row_mass s)

theorem rows_bound (L : Fin m → K × K) :
    ∑ i, total (fun v => log (size v (L i))) ≤ (m:ℝ) * rowHeight L := by
  simpa [nsmul_eq_mul] using sum_le_card_nsmul (univ : Finset (Fin m))
    (fun i => total (fun v => log (size v (L i)))) (rowHeight L) (fun i h => le_sup' (fun j => total fun v => log (size v (L j))) h)
end RankTwoFiniteImages

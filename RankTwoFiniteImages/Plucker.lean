module
public import RankTwoFiniteImages.Heights
/-! Local determinant calculus, with exact cancellation of the common scalar. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Real Finset Filter Polynomial
variable {K : Type} [Field K] {m : ℕ} {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}
  {v : AbsoluteValue K ℝ} {t : ℝ}

/-- An upper bound t on the factor in the maximum form of the triangle inequality. -/
def Triangle (v : AbsoluteValue K ℝ) (t : ℝ) :=
  0 < t ∧ ∀ x y, v (x+y) ≤ t * max (v x) (v y)

theorem tri_inf (w : InfinitePlace K) : Triangle w.val 2 :=
  ⟨by norm_num, fun x y => (w.val.add_le _ _).trans (by
    linarith [le_max_left (w.val x) (w.val y),le_max_right (w.val x) (w.val y)])⟩
theorem tri_fin [NumberField K] (w : FinitePlace K) : Triangle w.val 1 :=
  ⟨zero_lt_one, fun x y => by rw [one_mul]; exact w.add_le x y⟩

theorem combine (h : Triangle v t) {x y : K} {b : ℝ} (hx : v x ≤ b) (hy : v y ≤ b) :
    v (x-y) ≤ t * b := by
  rw [sub_eq_add_neg]
  apply (h.2 _ _).trans
  rw [map_neg_eq_map]
  exact mul_le_mul_of_nonneg_left (max_le hx hy) h.1.le

theorem det_bound (h : Triangle v t) (r s : K × K) :
    v (wedge r s) ≤ t * (size v r * size v s) := by
  apply combine h <;> rw [map_mul]
  · exact mul_le_mul (le_max_left ..) (le_max_right ..) (v.nonneg _) ((v.nonneg _).trans (le_max_left ..))
  · exact mul_le_mul (le_max_right ..) (le_max_left ..) (v.nonneg _) ((v.nonneg _).trans (le_max_left ..))

theorem eval_bound (h : Triangle v t) (r : K × K) (a q : ℤ) :
    v (ev r a q) ≤ t * (size v r * size v (point K a q)) := by
  apply (h.2 _ _).trans
  rw [map_mul, map_mul]
  apply mul_le_mul_of_nonneg_left _ h.1.le
  exact max_le
    (mul_le_mul (le_max_left ..) (le_max_left ..) (v.nonneg _) ((v.nonneg _).trans (le_max_left ..)))
    (mul_le_mul (le_max_right ..) (le_max_right ..) (v.nonneg _) ((v.nonneg _).trans (le_max_left ..)))

theorem clear_minor (L : Fin m → K × K) (a q : ℤ) {i j : Fin m} (h : i ≠ j) :
    minor L a q (i,j) * ev (L j) a q * ev (L i) a q =
      wedge (L i) (L j) * ∏ k, ev (L k) a q := by
  simp only [minor, mul_assoc]
  rw [← mul_assoc (∏ k ∈ (univ.erase i).erase j, ev (L k) a q),
    prod_erase_mul _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩), prod_erase_mul _ _ (mem_univ _)]

theorem minor_ne [NumberField K] (s : Split f L c) (hx : value f m a q ≠ 0) {i j : Fin m} (h : i ≠ j) :
    minor L a q (i,j) ≠ 0 :=
  mul_ne_zero (s.2.2.2.2.2.2.2.1 i j h) (prod_ne_zero_iff.mpr fun k _ => ev_ne s hx k)

variable [NeZero m]
/-- Local sup norm of the cleared Plücker coordinates. -/
def peak (v : AbsoluteValue K ℝ) (L : Fin m → K × K) (a q : ℤ) :=
  univ.sup' univ_nonempty fun ij => v (minor L a q ij)

theorem le_peak (v : AbsoluteValue K ℝ) (L : Fin m → K × K) (a q : ℤ) (i j : Fin m) :
    v (minor L a q (i,j)) ≤ peak v L a q :=
  le_sup' (fun ij => v (minor L a q ij)) (mem_univ (i,j))

theorem pair (s : Split f L c) : ∃ i j : Fin m, i ≠ j :=
  ⟨⟨0,by have := s.2.2.2.2.1; omega⟩,⟨1,s.2.2.2.2.1⟩, by simp⟩

theorem peak_pos [NumberField K] (s : Split f L c) (hx : value f m a q ≠ 0) (v : AbsoluteValue K ℝ) :
    0 < peak v L a q := by
  obtain ⟨i,j,h⟩ := pair s
  exact (v.pos_iff.mpr (minor_ne s hx h)).trans_le (le_peak ..)

theorem plane_mass [NumberField K] (_s : Split f L c) (_hx : value f m a q ≠ 0) :
    Mass (fun v _ => log (peak v L a q)) (plane L a q) := by
  apply Mass.of_total (D := fun v => log (peak v L a q))
  filter_upwards [eventually_all.mpr (fun ij => eventually_unit (minor L a q ij))] with w hw
  obtain ⟨ij,_,he⟩ := exists_mem_eq_sup' univ_nonempty fun ij => w.val (minor L a q ij)
  change peak w.val L a q = _ at he
  rw [he]
  rcases hw ij with eq|eq <;> simp [eq]

theorem point_pos (hc : IsCoprime a q) (v : AbsoluteValue K ℝ) [CharZero K] :
    0 < size v (point K a q) := by
  rcases hc.ne_zero_or_ne_zero with h|h
  · exact (v.pos_iff.mpr (Int.cast_ne_zero.mpr h)).trans_le (le_max_left ..)
  · exact (v.pos_iff.mpr (Int.cast_ne_zero.mpr h)).trans_le (le_max_right ..)

theorem local_upper [NumberField K] (s : Split f L c) (hx : value f m a q ≠ 0)
    (hc : IsCoprime a q) (h : Triangle v t) :
    log (peak v L a q) ≤ ((m:ℝ)-2) * log (size v (point K a q)) +
      (∑ i, log (size v (L i))) + ((m:ℝ)-1) * log t := by
  obtain ⟨⟨i,j⟩,_,he⟩ := exists_mem_eq_sup' univ_nonempty fun ij => v (minor L a q ij)
  change peak v L a q = _ at he
  have hn : i ≠ j := by
    rintro rfl
    have hh := peak_pos s hx v
    simp [he,minor,wedge,mul_comm] at hh
  have hp r := zero_lt_one.trans_le (size_one v (s.2.2.2.2.2.2.1 r))
  let S := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hn.symm,mem_univ _⟩
  have hp' := point_pos hc v
  have hd := log_le_log (v.pos_iff.mpr (s.2.2.2.2.2.2.2.1 i j hn)) (det_bound h _ _)
  rw [log_mul h.1.ne' (mul_pos (hp i) (hp j)).ne', log_mul (hp i).ne' (hp j).ne'] at hd
  have hb (k : Fin m) :
      log (v (ev (L k) a q)) ≤ log t + (log (size v (L k)) + log (size v (point K a q))) := by
    have hk := log_le_log (v.pos_iff.mpr (ev_ne s hx k)) (eval_bound h _ _ _)
    rwa [log_mul h.1.ne' (mul_pos (hp k) hp').ne', log_mul (hp k).ne' hp'.ne'] at hk
  rw [he,minor,map_mul,map_prod,log_mul (v.pos_iff.mpr (s.2.2.2.2.2.2.2.1 i j hn)).ne'
    (prod_ne_zero_iff.mpr fun k _ => (v.pos_iff.mpr (ev_ne s hx k)).ne'),
    log_prod (fun k _ => (v.pos_iff.mpr (ev_ne s hx k)).ne')]
  refine (add_le_add hd (sum_le_sum (s := S) (fun k _ => hb k))).trans ?_
  have hr := sum_erase_add univ (fun k => log (size v (L k))) (mem_univ i)
  have hs := sum_erase_add (univ.erase i) (fun k => log (size v (L k))) hj
  have hcard : (S.card:ℝ) = (m:ℝ)-2 := by
    rw [show S.card = m-2 by simp [S,card_erase_of_mem hj]; omega,
      Nat.cast_sub s.2.2.2.2.1,Nat.cast_ofNat]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,hcard]
  unfold S
  linarith

theorem plucker_upper [NumberField K] (s : Split f L c) (hx : value f m a q ≠ 0)
    (hc : IsCoprime a q) :
    plane L a q ≤ ((m:ℝ)-2) * H a q + m * rowHeight L + ((m:ℝ)-1) * log 2 := by
  have k := (((point_mass K hc).scale ((m:ℝ)-2)).add (rows_mass s)).add
    ((Mass.arch K (A := log) log_one).scale ((m:ℝ)-1))
  exact ((plane_mass s hx).le k (fun w => local_upper s hx hc (tri_inf w))
    (fun w => local_upper s hx hc (tri_fin w))).trans
      (by linarith [rows_bound L])
end RankTwoFiniteImages

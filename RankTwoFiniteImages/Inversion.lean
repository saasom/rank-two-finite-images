module
public import RankTwoFiniteImages.Plucker
/-! Recover the input from two adjacent Plücker coordinates by Cramer's rule. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Real Finset Polynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}

omit [NeZero m] in
theorem recover (s : Split f L c) (hx : value f m a q ≠ 0)
    {i j k : Fin m} (ij : i ≠ j) (kj : k ≠ j) (ik : i ≠ k) :
    ∃ z : K, z ≠ 0 ∧
    z * a = minor L a q (k,j) * wedge (L i) (L j) * (L k).2 -
      minor L a q (i,j) * wedge (L k) (L j) * (L i).2 ∧
    z * q = minor L a q (i,j) * wedge (L k) (L j) * (L i).1 -
      minor L a q (k,j) * wedge (L i) (L j) * (L k).1 := by
  let E (l : Fin m) := ev (L l) a q
  let b := minor L a q (k,j) * wedge (L i) (L j) / E i
  have he (l) : E l ≠ 0 := ev_ne s hx l
  have hw := s.2.2.2.2.2.2.2.1
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero (minor_ne s hx kj) (hw _ _ ij)) (he i)
  have bi : b * E i = minor L a q (k,j) * wedge (L i) (L j) := div_mul_cancel₀ _ (he i)
  have bk : b * E k = minor L a q (i,j) * wedge (L k) (L j) := by
    apply mul_right_cancel₀ (mul_ne_zero (he j) (he i))
    calc
      _ = minor L a q (k,j) * E j * E k * wedge (L i) (L j) := by linear_combination E j * E k * bi
      _ = minor L a q (i,j) * E j * E i * wedge (L k) (L j) := by
        unfold E
        rw [clear_minor _ _ _ kj,clear_minor _ _ _ ij]
        ring
      _ = _ := by ring
  refine ⟨b * wedge (L i) (L k), mul_ne_zero hb (hw _ _ ik), ?_, ?_⟩ <;>
    rw [← bi, ← bk] <;> unfold E ev wedge <;> ring

omit [NumberField K] in
theorem cross_bound {v : AbsoluteValue K ℝ} {t : ℝ} (h : Triangle v t)
    (i j k : Fin m) {x : K} (hx : v x ≤ size v (L k)) :
    v (minor L a q (k,j) * wedge (L i) (L j) * x) ≤
      peak v L a q * (t * (size v (L i) * size v (L j))) * size v (L k) := by
  rw [map_mul, map_mul]
  exact mul_le_mul (mul_le_mul (le_peak ..) (det_bound h _ _) (v.nonneg _)
    ((v.nonneg _).trans (le_peak v L a q k j))) hx (v.nonneg _)
    (mul_nonneg ((v.nonneg _).trans (le_peak v L a q k j))
      ((v.nonneg _).trans (det_bound h _ _)))

theorem inverse_three (s : Split f L c) (hx : value f m a q ≠ 0) (hc : IsCoprime a q)
    (hm : 3 ≤ m) : H a q ≤ plane L a q + 3*rowHeight L + 2*log 2 := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,hm⟩
  obtain ⟨z,hz,h1,h2⟩ := recover s hx (i := i) (j := j) (k := k)
    (by simp [i,j]) (by simp [k,j]) (by simp [i,k])
  have e {v : AbsoluteValue K ℝ} {t : ℝ} (h : Triangle v t) :
      log (v z) + log (size v (point K a q)) ≤
      log (peak v L a q) + log (size v (L i)) + log (size v (L j)) +
      log (size v (L k)) + 2 * log t := by
    let B := peak v L a q * (t * (size v (L i) * size v (L j))) * size v (L k)
    have l (x) (hl : v x ≤ size v (L k)) :
        v (minor L a q (k,j) * wedge (L i) (L j) * x) ≤ B := cross_bound h i j k hl
    have r (x) (hr : v x ≤ size v (L i)) :
        v (minor L a q (i,j) * wedge (L k) (L j) * x) ≤ B := by
      apply (cross_bound (L := L) (a := a) (q := q) h k j i hr).trans_eq
      unfold B
      ring
    have hv : v z * size v (point K a q) ≤ t * B := by
      rw [size, point, mul_max_of_nonneg _ _ (v.nonneg _)]
      simp only [← map_mul, h1,h2]
      exact max_le (combine h (l _ (le_max_right ..)) (r _ (le_max_right ..)))
        (combine h (r _ (le_max_left ..)) (l _ (le_max_left ..)))
    have hp u := zero_lt_one.trans_le (size_one v (s.2.2.2.2.2.2.1 u))
    have hm' := peak_pos s hx v
    have ht := h.1
    have hi := hp i
    have hj := hp j
    have hk := hp k
    rw [← log_mul (v.pos_iff.mpr hz).ne' (point_pos hc v).ne']
    apply (log_le_log (mul_pos (v.pos_iff.mpr hz) (point_pos hc v)) hv).trans
    unfold B
    repeat rw [log_mul (by positivity) (by positivity)]
    linarith
  have hu := ((((plane_mass s hx).add (row_mass s i)).add (row_mass s j)).add
    (row_mass s k)).add ((Mass.arch K (A := log) log_one).scale 2)
  have h := ((Mass.scalar hz).add (point_mass K hc)).le hu
    (fun w => e (tri_inf w)) (fun w => e (tri_fin w))
  have u (l : Fin m) : total (fun v => log (size v (L l))) ≤ rowHeight L :=
    le_sup' (fun n => total (fun v => log (size v (L n)))) (mem_univ l)
  linarith [u i,u j,u k]

theorem plucker_inverse (s : Split f L c) (hx : value f m a q ≠ 0) (hc : IsCoprime a q)
    (hm : 3 ≤ m) : H a q ≤ plane L a q + 5*rowHeight L + 2*log 2 := by
  linarith [inverse_three s hx hc hm, row_nn s]

theorem two_plane (s : Split f L c) (hx : value f m a q ≠ 0) (hm : m = 2) :
    plane L a q = 0 := by
  subst m
  have hn := s.2.2.2.2.2.2.2.1 0 1 (by simp)
  have e (v : AbsoluteValue K ℝ) : peak v L a q = v (wedge (L 0) (L 1)) := by
    have e01 : minor L a q (0,1) = wedge (L 0) (L 1) := by
      simp [minor, show ((univ : Finset (Fin 2)).erase 0).erase 1 = ∅ by ext u; fin_cases u <;> simp]
    have e10 : minor L a q (1,0) = -wedge (L 0) (L 1) := by
      simp [minor, show ((univ : Finset (Fin 2)).erase 1).erase 0 = ∅ by ext u; fin_cases u <;> simp,wedge]
      ring
    refine le_antisymm (sup'_le _ _ ?_) (e01 ▸ le_peak v L a q 0 1)
    rintro ⟨i,j⟩ _
    fin_cases i <;> fin_cases j
    · simp [minor,wedge,mul_comm,v.nonneg]
    · exact le_of_eq (congrArg v e01)
    · exact le_of_eq ((congrArg v e10).trans (v.map_neg _))
    · simp [minor,wedge,mul_comm,v.nonneg]
  have u := plane_mass s hx
  have l := Mass.scalar hn
  exact le_antisymm (u.le l (fun _ => by rw [e]) (fun _ => by rw [e]))
    (l.le u (fun _ => by rw [e]) (fun _ => by rw [e]))

/-- On the line spanned by the input all normalized evaluations are one. -/
theorem line_cut (s : Split f L c) (hx : value f m a q ≠ 0) :
    total (K := K) (fun v => log (univ.sup' univ_nonempty fun i =>
      v (ev (L i) a q / ev (L i) a q))) = 0 := by
  simp [div_self (ev_ne s hx _), total]
end RankTwoFiniteImages

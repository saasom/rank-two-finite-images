module
public import RankTwoFiniteImages.Places
/-! Primitivity and Gauss multiplicativity compute the sum even at colliding roots. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Polynomial Real Finset
variable {K : Type} [Field K] [NumberField K] {m p : ℕ} {v : FinitePlace K}
  {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}

theorem base_prime (v : FinitePlace K) : ∃ p : ℕ, p.Prime ∧ v ∈ above K p := by
  obtain ⟨p, n, _, h, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.maximalIdeal.asIdeal
  exact ⟨p, hp, (mem_above hp.ne_zero).mpr (by simpa using (int_mem v p).mp (by simpa))⟩

theorem gauss_primitive (v : FinitePlace K) (hf : f.IsPrimitive) :
    (f.map (Int.castRingHom K)).gaussNorm v.val 1 = 1 := by
  obtain ⟨p,hp,hv⟩ := base_prime v
  refine le_antisymm ?_ (le_of_not_gt fun h => ?_)
  · obtain ⟨i, hi⟩ := exists_eq_gaussNorm v.val 1 (f.map (Int.castRingHom K))
    rw [hi, coeff_map, one_pow, mul_one]
    exact int_le _ _
  · apply (Nat.prime_iff_prime_int.mp hp).not_isUnit (hf _ ((C_dvd_iff_dvd_coeff _ _).mpr ?_))
    intro i
    apply (small_iff hp hv _).mp
    have hh := lt_of_le_of_lt (le_gaussNorm v.val _ zero_le_one i) h
    rwa [coeff_map, one_pow, mul_one] at hh

omit [NumberField K] in
theorem gauss_row (v : AbsoluteValue K ℝ) (r : K × K) :
    (C r.1 * X + C r.2).gaussNorm v 1 = size v r := by
  let P := C r.1 * X + C r.2
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨i, hi⟩ := exists_eq_gaussNorm v 1 P
    change P.gaussNorm v 1 ≤ _
    rw [hi, one_pow, mul_one]
    rcases i with _|(_|i)
    · simp [P, size]
    · simp [P, size]
    · simp [P, coeff_mul_X, size, v.nonneg]
  · simpa [P] using le_gaussNorm v P zero_le_one 1
  · simpa [P] using le_gaussNorm v P zero_le_one 0

theorem gauss (s : Split f L c) (v : FinitePlace K) :
    v c * ∏ i, size v.val (L i) = 1 := by
  obtain ⟨hf,_,_,_,_,_,_,_,h,_⟩ := s
  have hn : IsNonarchimedean v.val := v.add_le
  have H (t : Finset (Fin m)) :
      (∏ i ∈ t, (C (L i).1 * X + C (L i).2)).gaussNorm v.val 1 =
        ∏ i ∈ t, size v.val (L i) := by
    induction t using Finset.induction_on with
    | empty => rw [prod_empty, prod_empty, ← C_1 (R := K), gaussNorm_C, map_one]
    | @insert i t hi ih =>
      rw [prod_insert hi, prod_insert hi, gaussNorm_mul hn zero_lt_one, gauss_row, ih]
  have he := gauss_primitive v hf
  rw [h, gaussNorm_mul hn zero_lt_one, gaussNorm_C, H] at he
  exact he

theorem ev_ne (s : Split f L c) (hx : value f m a q ≠ 0) (i : Fin m) :
    ev (L i) a q ≠ 0 := by
  have h : (value f m a q : K) ≠ 0 := Int.cast_ne_zero.mpr hx
  rw [s.2.2.2.2.2.2.2.2.2 a q] at h
  exact prod_ne_zero_iff.mp (right_ne_zero_of_mul h) _ (mem_univ i)

omit [NumberField K] in
theorem size_one (v : AbsoluteValue K ℝ) {r : K × K} (h : r.1 = 1 ∨ r.2 = 1) :
    1 ≤ size v r := by
  rcases h with h|h <;> simp [size, h]

theorem ev_le (v : FinitePlace K) (r : K × K) (a q : ℤ) : v (ev r a q) ≤ size v.val r := by
  apply (v.add_le _ _).trans
  rw [map_mul, map_mul]
  exact max_le_max (mul_le_of_le_one_right (apply_nonneg v _) (int_le v a))
    (mul_le_of_le_one_right (apply_nonneg v _) (int_le v q))

theorem integral_contact (v : FinitePlace K) {r : K × K} (hx : ev r a q ≠ 0) :
    ∃ n : ℕ, contact v r a q = n * step v := by
  have hs := ev_le v r a q
  have he := (FinitePlace.pos_iff (w := v)).mpr hx
  have h := sub_nonneg.mpr (log_le_log he hs)
  obtain ⟨d,hd⟩ : ∃ d : ℤ, log (size v.val r) = d * step v := by
    rcases max_choice (v r.1) (v r.2) with h|h
    · change size v.val r = _ at h
      rw [h] at hs ⊢
      exact lattice v (FinitePlace.pos_iff.mp (he.trans_le hs))
    · change size v.val r = _ at h
      rw [h] at hs ⊢
      exact lattice v (FinitePlace.pos_iff.mp (he.trans_le hs))
  obtain ⟨b,hb⟩ := lattice v hx
  rw [hd,hb,← sub_mul,← Int.cast_sub] at h
  have h' : 0 ≤ d-b := by exact_mod_cast nonneg_of_mul_nonneg_left h (step_pos v)
  refine ⟨(d-b).toNat, ?_⟩
  rw [contact, hd, hb, ← sub_mul, ← Int.cast_sub, ← Int.cast_natCast, Int.toNat_of_nonneg h']

theorem gauss_sum (s : Split f L c) (hx : value f m a q ≠ 0) (v : FinitePlace K) :
    ∑ i, contact v (L i) a q = -log (v (value f m a q)) := by
  have he i := ((FinitePlace.pos_iff (w := v)).mpr (ev_ne s hx i)).ne'
  have hs i := (zero_lt_one.trans_le (size_one v.val (s.2.2.2.2.2.2.1 i))).ne'
  have hc := ((FinitePlace.pos_iff (w := v)).mpr s.2.2.2.2.2.1).ne'
  have hg := congrArg log (gauss s v)
  rw [log_mul hc (prod_ne_zero_iff.mpr fun i _ => hs i), log_prod (fun i _ => hs i), log_one] at hg
  simp only [contact, sum_sub_distrib, s.2.2.2.2.2.2.2.2.2 a q, map_mul, map_prod]
  rw [log_mul hc (prod_ne_zero_iff.mpr fun i _ => he i), log_prod (fun i _ => he i)]
  linarith

/-- Divide out the local degree to recover the p-normalized sum. -/
theorem normalized_sum (s : Split f L c) (hx : value f m a q ≠ 0)
    (hp : p.Prime) (hv : v ∈ above K p) :
    ∑ i, contact v (L i) a q / ((ram v : ℝ) * res v) =
      (value f m a q).natAbs.factorization p * log p := by
  rw [← sum_div, gauss_sum s hx, int_log hp hv hx, weight hp hv, step_eq hp hv]
  have he := ram_pos v
  have hf := res_pos v
  field_simp
end RankTwoFiniteImages

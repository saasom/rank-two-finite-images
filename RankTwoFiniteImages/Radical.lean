module
public import RankTwoFiniteImages.Gauss
/-! The maximum detects each prime outside the discriminant. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Polynomial Real Finset
variable {K : Type} [Field K] [NumberField K] {m p : ℕ} [NeZero m] {v : FinitePlace K}
  {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}

theorem logs (n : ℕ) : logRad n = ∑ p ∈ n.primeFactors, log (p : ℝ) := by
  rw [logRad, Nat.cast_prod, log_prod]
  exact fun i hi => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hi).ne_zero

theorem logRad_le {n : ℕ} (hn : n ≠ 0) : logRad n ≤ log n := by
  apply log_le_log
  · exact Nat.cast_pos.mpr (prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem logp {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < log p :=
  log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)

theorem contact_nn (v : FinitePlace K) {r : K × K} (he : ev r a q ≠ 0) :
    0 ≤ contact v r a q := by
  obtain ⟨n,hn⟩ := integral_contact v he
  rw [hn]
  exact mul_nonneg (Nat.cast_nonneg _) (step_pos v).le

theorem clip_nn (hp : p.Prime) (hv : v ∈ above K p) (he : ∀ i, ev (L i) a q ≠ 0) :
    0 ≤ clip L a q p v :=
  le_min ((contact_nn v (he 0)).trans (le_sup' (fun i => contact v (L i) a q) (mem_univ 0)))
    (weight_pos hp hv).le

/-- Local boundary for an arbitrary sublist at an unramified place. -/
theorem detects (hp : p.Prime) (hv : v ∈ above K p) (hr : ram v = 1)
    (he : ∀ i, ev (L i) a q ≠ 0) :
    clip L a q p v = -log (v p) ↔ ∃ i, 0 < contact v (L i) a q := by
  rw [clip, min_eq_right_iff]
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => contact v (L i) a q)
    exact ⟨i, (weight_pos hp hv).trans_le (h.trans_eq hi)⟩
  · rintro ⟨i,hi⟩
    refine le_trans ?_ (le_sup' (fun i => contact v (L i) a q) (mem_univ i))
    obtain ⟨n,hn⟩ := integral_contact v (he i)
    have h : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h => by simp [hn,h] at hi
    rw [weight hp hv, hr, hn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (step_pos v).le

theorem prime_hit (s : Split f L c) (hx : value f m a q ≠ 0)
    (hp : p ∈ (value f m a q).natAbs.primeFactors) (hv : v ∈ above K p)
    (hd : ¬ p ∣ (discr K).natAbs) : clip L a q p v = -log (v p) := by
  obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
  apply (detects h hv (good h hv hd) (ev_ne s hx)).mpr
  by_contra! hn
  have hh := gauss_sum s hx v
  have ht := sum_nonpos (s := univ) (fun i _ => hn i)
  rw [hh] at ht
  exact (not_le.mpr (neg_pos.mpr (log_neg (FinitePlace.pos_iff.mpr (Int.cast_ne_zero.mpr hx))
    ((small_iff h hv _).mpr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr d)))))) ht

theorem cost_nonneg (he : ∀ i, ev (L i) a q ≠ 0) (n : ℕ) : 0 ≤ cost L a q n :=
  div_nonneg (sum_nonneg fun _ hp => sum_nonneg fun _ hv =>
    clip_nn (Nat.prime_of_mem_primeFactors hp) hv he) (deg_pos K).le

theorem rank2_finite_image_radical_comparison (s : Split f L c)
    (hx : value f m a q ≠ 0) :
    0 ≤ logRad (value f m a q).natAbs - cost L a q (value f m a q).natAbs ∧
    logRad (value f m a q).natAbs - cost L a q (value f m a q).natAbs ≤ disc K := by
  let n := (value f m a q).natAbs
  let d := (discr K).natAbs
  have hd := Int.natAbs_ne_zero.mpr (discr_ne_zero K)
  let loss (p : ℕ) := log p - (∑ v ∈ above K p, clip L a q p v) / Module.finrank ℚ K
  have e : logRad n - cost L a q n = ∑ p ∈ n.primeFactors, loss p := by
    rw [logs, cost, sum_div, ← sum_sub_distrib]
  change 0 ≤ logRad n - cost L a q n ∧ logRad n - cost L a q n ≤ log d
  rw [e]
  constructor
  · apply sum_nonneg
    intro p h
    rw [show loss p = _ from rfl, sub_nonneg, div_le_iff₀ (deg_pos K), mul_comm,
      ← weights K (Nat.prime_of_mem_primeFactors h)]
    exact sum_le_sum fun v _ => min_le_right _ _
  · refine le_trans ?_ (logRad_le hd)
    rw [logs]
    calc
      _ ≤ ∑ p ∈ n.primeFactors, if p ∈ d.primeFactors then log p else 0 := by
        apply sum_le_sum
        intro p h
        have hp := Nat.prime_of_mem_primeFactors h
        split
        · exact sub_le_self _ (div_nonneg (sum_nonneg fun _ hv => clip_nn hp hv (ev_ne s hx))
            (deg_pos K).le)
        · rename_i hh
          have h' : ¬ p ∣ d := fun hh' => hh (Nat.mem_primeFactors.mpr ⟨hp,hh',hd⟩)
          unfold loss
          rw [sum_congr rfl (fun _ hv => prime_hit s hx h hv h'), weights K hp,
            mul_div_cancel_left₀ _ (deg_pos K).ne', sub_self]
      _ ≤ ∑ p ∈ d.primeFactors, log (p : ℝ) := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx' => (mem_filter.mp hx').2)
          (fun _ h _ => (logp h).le)
end RankTwoFiniteImages

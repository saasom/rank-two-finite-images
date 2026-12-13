module
public import RankTwoFiniteImages.Radical
/-! Local-to-global test independent of whether the list is Galois-stable. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Real Finset Polynomial
variable {K : Type} [Field K] [NumberField K] {m p : ℕ} [NeZero m]
  {L : Fin m → K × K} {a q : ℤ} {v : FinitePlace K}

theorem unramified_integral (hp : p.Prime) (hv : v ∈ above K p) (hr : ram v = 1)
    {r : K × K} (he : ev r a q ≠ 0) :
    ∃ n : ℕ, contact v r a q / ((ram v:ℝ) * res v) = n * log p := by
  obtain ⟨n,hn⟩ := integral_contact v he
  refine ⟨n,?_⟩
  rw [hn,step_eq hp hv,hr,Nat.cast_one,one_mul]
  have := res_pos v
  field_simp

omit [NeZero m] in
theorem outside {f : ℤ[X]} {c : K} (s : Split f L c) (hx : value f m a q ≠ 0)
    (hp : p.Prime) (hv : v ∈ above K p) (h : ¬p ∣ (value f m a q).natAbs) :
    ∀ i, contact v (L i) a q = 0 := by
  have h1 := (int_le v (value f m a q)).eq_of_not_lt fun h' =>
    h (by simpa using Int.natAbs_dvd_natAbs.mpr ((small_iff hp hv _).mp h'))
  have hs := gauss_sum s hx v
  rw [h1,log_one,neg_zero] at hs
  exact fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => contact_nn v (ev_ne s hx j))).mp
    hs i (mem_univ _)

/-- The exact prime-by-prime criterion. For any retained list, full recovery
means that every place above this prime sees some retained factor. -/
theorem recovery_iff (hp : p.Prime) (hd : ¬ p ∣ (discr K).natAbs)
    (he : ∀ i, ev (L i) a q ≠ 0) :
    (∑ v ∈ above K p, clip L a q p v) / Module.finrank ℚ K = log p ↔
    ∀ v ∈ above K p, ∃ i, 0 < contact v (L i) a q := by
  rw [div_eq_iff (deg_pos K).ne',mul_comm,← weights K hp,
    sum_eq_sum_iff_of_le (fun v _ => show clip L a q p v ≤ -log (v p) from min_le_right _ _)]
  exact forall_congr' fun v => forall_congr' fun hv => detects hp hv (good hp hv hd) he
end RankTwoFiniteImages

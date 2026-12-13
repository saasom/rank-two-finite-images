module
public import RankTwoFiniteImages.Defs
/-! Local degrees and discrete logarithms with the product-formula convention. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Real Finset
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {v : FinitePlace K}

theorem deg_pos (K : Type) [Field K] [NumberField K] : (0:ℝ) < Module.finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem int_le (v : FinitePlace K) (z : ℤ) : v z ≤ 1 := by
  rw [← v.norm_embedding_eq, FinitePlace.norm_embedding]
  exact HeightOneSpectrum.adicAbv_intCast_le_one K _ _

theorem nat_le (v : FinitePlace K) (n : ℕ) : v n ≤ 1 := by simpa using int_le v n

theorem mem_above (hp : p ≠ 0) : v ∈ above K p ↔ v p < 1 := by
  classical
  rw [above, dite_eq_right hp]
  refine (Set.Finite.mem_toFinset _).trans ?_
  exact (nat_le v p).lt_iff_ne.symm

theorem int_mem (v : FinitePlace K) (z : ℤ) :
    (z : 𝓞 K) ∈ v.maximalIdeal.asIdeal ↔ v z < 1 := by
  rw [← FinitePlace.norm_lt_one_iff_mem K, map_intCast, v.norm_embedding_eq]

theorem lies (hp : p.Prime) (hv : v ∈ above K p) :
    v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  rw [Ideal.liesOver_span_iff (Ideal.IsPrime.ne_top inferInstance)
    (Nat.prime_iff_prime_int.mp hp), map_natCast, ← Int.cast_natCast, int_mem, Int.cast_natCast]
  exact (mem_above hp.ne_zero).mp hv

theorem small_iff (hp : p.Prime) (hv : v ∈ above K p) (z : ℤ) :
    v z < 1 ↔ (p : ℤ) ∣ z := by
  have _ := lies hp hv
  rw [← int_mem, ← eq_intCast (algebraMap ℤ (𝓞 K)), ← Ideal.mem_comap, ← Ideal.under_def,
      ← v.maximalIdeal.asIdeal.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton]

theorem small_nat (hp : p.Prime) (hv : v ∈ above K p) (n : ℕ) :
    v n < 1 ↔ p ∣ n := by simpa [Int.natCast_dvd_natCast] using small_iff hp hv n

/-- Ramification index of the prime of v over ℤ. -/
def ram (v : FinitePlace K) := v.maximalIdeal.asIdeal.ramificationIdx ℤ
/-- Residue degree of the prime of v over ℤ. -/
def res (v : FinitePlace K) := v.maximalIdeal.asIdeal.inertiaDeg ℤ

theorem step_pos (v : FinitePlace K) : 0 < step v :=
  log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
theorem ram_pos (v : FinitePlace K) : 0 < ram v := Ideal.ramificationIdx_pos _ _
theorem res_pos (v : FinitePlace K) : 0 < res v := Ideal.inertiaDeg_pos _ _

theorem step_eq (hp : p.Prime) (hv : v ∈ above K p) : step v = res v * log p := by
  have _ := lies hp hv
  rw [step, ← Ideal.natAbs_pow_inertiaDeg (p : ℤ), Int.natAbs_natCast, Nat.cast_pow, log_pow]
  rfl

theorem weight (hp : p.Prime) (hv : v ∈ above K p) : -log (v p) = ram v * step v := by
  have _ := lies hp hv
  have h := v.apply_mul_absNorm_pow_eq_one (x := (p : 𝓞 K)) (by exact_mod_cast hp.ne_zero)
  have e := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
    (Ideal.span {(p : ℤ)}) v.maximalIdeal.asIdeal (by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      apply Ideal.span_singleton_eq_bot.not.mpr
      exact_mod_cast hp.ne_zero)
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at e
  rw [← e, show ((p : 𝓞 K) : K) = p by simp] at h
  have h' := congrArg log h
  rw [log_mul (FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)).ne'
      (pow_ne_zero _ (by exact_mod_cast (lt_trans Nat.zero_lt_one
        (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne')), log_pow, log_one] at h'
  unfold ram step
  linarith

theorem weight_pos (hp : p.Prime) (hv : v ∈ above K p) : 0 < -log (v p) := by
  rw [weight hp hv]
  exact mul_pos (Nat.cast_pos.mpr (ram_pos v)) (step_pos v)

theorem good (hp : p.Prime) (hv : v ∈ above K p) (hd : ¬ p ∣ (discr K).natAbs) :
    ram v = 1 := by
  have un := (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp
    (fun h => hd (by simpa using Int.natAbs_dvd_natAbs.mpr h))
  have _ := un v.maximalIdeal.asIdeal inferInstance ((int_mem _ _).mpr
    (by simpa using (mem_above hp.ne_zero).mp hv))
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

theorem lattice (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, log (v x) = n * step v := by
  refine ⟨(v.maximalIdeal.valuation K x).log, ?_⟩
  rw [← v.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ ((v.maximalIdeal.valuation K).ne_zero_iff.mpr hx),
    NNReal.coe_zpow, log_zpow]
  rfl

theorem product_logs {x : K} (hx : x ≠ 0) {s : Finset (FinitePlace K)}
    (hs : ∀ v : FinitePlace K, v x ≠ 1 → v ∈ s) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * log (w x)) = ∑ v ∈ s, -log (v x) := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (fun v hv => hs v hv)] at h
  have hn (v : FinitePlace K) : v x ≠ 0 := (FinitePlace.pos_iff.mpr hx).ne'
  have hw (w : InfinitePlace K) : w x ^ w.mult ≠ 0 :=
    pow_ne_zero _ (w.val.pos_iff.mpr hx).ne'
  have h' := congrArg log h
  rw [log_mul (prod_ne_zero_iff.mpr fun i _ => hw i) (prod_ne_zero_iff.mpr fun i _ => hn i),
    log_prod (fun i _ => hw i), log_prod (fun i _ => hn i), log_one] at h'
  simp only [log_pow] at h'
  rw [sum_neg_distrib]
  linarith

theorem weights (K : Type) [Field K] [NumberField K] (hp : p.Prime) :
    (∑ v ∈ above K p, -log (v p)) = Module.finrank ℚ K * log p := by
  rw [← product_logs (Nat.cast_ne_zero.mpr hp.ne_zero)
    (fun v h => (mem_above hp.ne_zero).mpr ((nat_le v _).lt_of_ne h))]
  simp only [InfinitePlace.map_natCast, ← sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq]

theorem int_log (hp : p.Prime) (hv : v ∈ above K p) {z : ℤ} (hz : z ≠ 0) :
    -log (v z) = z.natAbs.factorization p * -log (v p) := by
  have hn := Int.natAbs_ne_zero.mpr hz
  have eq : v (z.natAbs : K) = v z := by
    rw [Nat.cast_natAbs]
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Int.cast_neg, map_neg_eq_map]
  have hc := (nat_le v _).eq_of_not_lt ((small_nat hp hv _).not.mpr (Nat.not_dvd_ordCompl hp hn))
  have he := congrArg (fun n : ℕ => v n) (Nat.ordProj_mul_ordCompl_eq_self z.natAbs p)
  simp only [Nat.cast_mul, map_mul, hc, mul_one, Nat.cast_pow, map_pow] at he
  rw [← eq, ← he, log_pow, mul_neg]
end RankTwoFiniteImages

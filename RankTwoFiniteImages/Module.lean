module
public import RankTwoFiniteImages.Heights
import FiniteImages.Local
/-! The map y ↦ det(x,y) presents the local denominator module by a single
cyclic block. This identifies the clipped logarithm with a true maximum. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Real Finset IsLocalRing
variable {K : Type} [Field K] [NumberField K] {m p : ℕ} [NeZero m]
  {L : Fin m → K × K} {a q : ℤ} {v : FinitePlace K}

theorem length_eq (he : ∀ i, ev (L i) a q ≠ 0) (v : FinitePlace K) :
    (univ.sup' univ_nonempty fun i => contact v (L i) a q) = localLength L a q v * step v := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun i => contact v (L i) a q)
  obtain ⟨n,hn⟩ := integral_contact v (he j)
  rw [localLength,hj,hn,mul_div_cancel_right₀ _ (step_pos v).ne',Nat.floor_natCast]

theorem clip_eq (hp : p.Prime) (hv : v ∈ above K p) (he : ∀ i, ev (L i) a q ≠ 0) :
    clip L a q p v = log ((v.maximalIdeal.asIdeal.absNorm ^ min (localLength L a q v) (ram v) : ℕ):ℝ) := by
  rw [clip, length_eq he, weight hp hv, Nat.cast_pow, log_pow, Nat.cast_min,
    ← min_mul_of_nonneg _ _ (step_pos v).le]
  rfl

/-- Determinant of the input (a,q) and the integral test vector y. -/
def transverse (a q : ℤ) (y : 𝓞 K × 𝓞 K) : 𝓞 K := a*y.2 - q*y.1

theorem integral_norm (v : FinitePlace K) (z : 𝓞 K) : v z ≤ 1 := by
  rw [← v.norm_embedding_eq]
  exact FinitePlace.norm_le_one K _ z

theorem criterion (hc : IsCoprime a q) (v : FinitePlace K) (y : 𝓞 K × 𝓞 K) (r : K × K) :
    v (r.1 * (y.1:K) + r.2 * (y.2:K)) ≤ v (ev r a q) ↔
      size v.val r * v (transverse a q y) ≤ v (ev r a q) := by
  let U := r.1 * (y.1:K) + r.2 * (y.2:K)
  let E := ev r a q
  let d := (transverse a q y : K)
  have hd : d = a*(y.2:K)-q*(y.1:K) := by simp [d,transverse]
  have aux (x z : K) (hx : v x ≤ v E) (hz : v z ≤ v E) : v (x-z) ≤ v E := by
    rw [sub_eq_add_neg]
    apply (v.add_le _ _).trans
    rw [map_neg_eq_map]
    exact max_le hx hz
  have u (b : 𝓞 K) : v (E * (b:K)) ≤ v E := by
    rw [map_mul]
    exact mul_le_of_le_one_right (apply_nonneg _ _) (integral_norm ..)
  change v U ≤ v E ↔ max (v r.1) (v r.2) * v d ≤ v E
  rw [max_mul_of_nonneg _ _ (apply_nonneg v _), ← map_mul, ← map_mul,max_le_iff]
  constructor
  · intro h
    have b (n : ℤ) : v (U * n) ≤ v E := by
      rw [map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg _ _) (int_le ..)).trans h
    rw [show r.1*d = E*(y.2:K)-U*q by rw [hd]; unfold U E ev; ring,
        show r.2*d = U*a-E*(y.1:K) by rw [hd]; unfold U E ev; ring]
    exact ⟨aux _ _ (u _) (b _),aux _ _ (b _) (u _)⟩
  · rintro ⟨ha,hq⟩
    have h0 : max (v a) (v q) = 1 := point_unit hc v
    rw [← mul_one (v U), ← h0, mul_max_of_nonneg _ _ (apply_nonneg _ _), ← map_mul, ← map_mul,
        show U*a = E*(y.1:K) - -(r.2*d) by rw [hd]; unfold U E ev; ring,
        show U*q = E*(y.2:K) - r.1*d by rw [hd]; unfold U E ev; ring]
    exact max_le (aux _ _ (u _) (by rw [map_neg_eq_map]; exact hq)) (aux _ _ (u _) ha)

theorem mem_power (v : FinitePlace K) {d : 𝓞 K} (hd : d ≠ 0) (n : ℕ) :
    d ∈ v.maximalIdeal.asIdeal ^ n ↔ (n:ℝ) * step v ≤ -log (v d) := by
  have hn : Ideal.span {d} ≠ (⊥ : Ideal (𝓞 K)) := Ideal.span_singleton_eq_bot.not.mpr hd
  have hm := FiniteMultiplicity.of_prime_left
    (Ideal.prime_of_isPrime v.maximalIdeal.ne_bot inferInstance) hn
  have h := congrArg log (v.apply_mul_absNorm_pow_eq_one hd)
  rw [log_mul (FinitePlace.pos_iff.mpr (by simpa)).ne' (pow_ne_zero _ (by
    exact_mod_cast (lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne')),
    log_pow,log_one] at h
  rw [← Ideal.dvd_span_singleton,hm.pow_dvd_iff_le_multiplicity, ← neg_eq_of_add_eq_zero_left h, neg_neg, ← step,
      mul_le_mul_iff_left₀ (step_pos v), Nat.cast_le]

theorem denominator_kernel (hc : IsCoprime a q) (he : ∀ i, ev (L i) a q ≠ 0)
    (v : FinitePlace K) (y : 𝓞 K × 𝓞 K) :
    (∀ i, v ((L i).1 * (y.1:K) + (L i).2 * (y.2:K)) ≤ v (ev (L i) a q)) ↔
    transverse a q y ∈ v.maximalIdeal.asIdeal ^ localLength L a q v := by
  simp only [criterion hc v y]
  by_cases hd : transverse a q y = 0
  · simp [hd, apply_nonneg]
  rw [mem_power v hd, ← length_eq he v, sup'_le_iff]
  simp only [mem_univ, forall_true_left]
  apply forall_congr'
  intro i
  have hv := (FinitePlace.pos_iff (w := v)).mpr (he i)
  have hs := hv.trans_le (ev_le v (L i) a q)
  have hy : 0 < v (transverse a q y) := FinitePlace.pos_iff.mpr (by simpa)
  rw [← log_le_log_iff (mul_pos hs hy) hv,log_mul hs.ne' hy.ne',contact]
  constructor <;> intro h <;> linarith

theorem transverse_onto (K : Type) [Field K] [NumberField K] (hc : IsCoprime a q) :
    Function.Surjective (transverse (K := K) a q) := by
  obtain ⟨u,w,h⟩ := hc
  have e := congrArg (Int.cast : ℤ → 𝓞 K) h
  push_cast at e
  intro z
  exact ⟨(-w*z,u*z),by simp only [transverse]; linear_combination z * e⟩

/-- The ring of integers localized at the prime of v. -/
abbrev DVR (v : FinitePlace K) := Localization.AtPrime v.maximalIdeal.asIdeal
/-- Cyclic block of length n over the local ring at v. -/
abbrev cyclic (v : FinitePlace K) (n : ℕ) := DVR v ⧸ maximalIdeal (DVR v) ^ n

theorem local_presentation (v : FinitePlace K) (n : ℕ) :
    Nonempty ((𝓞 K ⧸ v.maximalIdeal.asIdeal ^ n) ≃ₐ[𝓞 K] cyclic v n) :=
  ⟨IsLocalization.AtPrime.equivQuotMaximalIdealPow _ _ _⟩

theorem actual_maximum (hp : p.Prime) (hv : v ∈ above K p) (he : ∀ i, ev (L i) a q ≠ 0) :
    ∃ N : ℕ, IsGreatest (Set.range fun g :
      cyclic v (localLength L a q v) →ₗ[DVR v] cyclic v (ram v) => Nat.card (LinearMap.range g)) N ∧
      clip L a q p v = log N := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (𝓞 K) v.maximalIdeal.ne_bot (DVR v)
  obtain ⟨ϖ,hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (DVR v)
  have eq := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hϖ
  have ec := (IsLocalization.AtPrime.equivQuotMaximalIdeal v.maximalIdeal.asIdeal (DVR v)).toEquiv.trans
    (Ideal.quotEquivOfEq eq).toEquiv
  have card : Nat.card (DVR v ⧸ Ideal.span {ϖ}) = v.maximalIdeal.asIdeal.absNorm := by
    rw [← Nat.card_congr ec, Ideal.absNorm_apply]
    rfl
  have : Finite (DVR v ⧸ Ideal.span {ϖ}) := Nat.finite_of_card_ne_zero (by
    rw [card]; exact (lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm _)).ne')
  let e (n : ℕ) : cyclic v n ≃ₗ[DVR v] FiniteImages.Blocks ϖ (fun _ : Fin 1 => n) :=
    (Ideal.quotientEquivAlgOfEq (DVR v) (show maximalIdeal (DVR v) ^ n = Ideal.span {ϖ^n} by rw [eq, Ideal.span_singleton_pow])).toLinearEquiv.trans
      (LinearEquiv.piUnique (DVR v) (fun _ : Fin 1 => DVR v ⧸ Ideal.span {ϖ^n})).symm
  have g := FiniteImages.dvr_maximum_image ϖ hϖ (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (e (localLength L a q v)) (e (ram v))
  simp only [card,Fin.sum_univ_one] at g
  exact ⟨_,g,clip_eq hp hv he⟩

/-- A surjective map from the test lattice to the very source block in
actual_maximum, with kernel exactly the vectors giving integral evaluations. -/
theorem present_source (hc : IsCoprime a q) (he : ∀ i, ev (L i) a q ≠ 0)
    (v : FinitePlace K) :
    ∃ φ : (𝓞 K × 𝓞 K) →ₗ[𝓞 K] cyclic v (localLength L a q v),
      Function.Surjective φ ∧ ∀ y, φ y = 0 ↔
        ∀ i, v ((L i).1 * (y.1:K) + (L i).2 * (y.2:K)) ≤ v (ev (L i) a q) := by
  let D : (𝓞 K × 𝓞 K) →ₗ[𝓞 K] 𝓞 K := {
    toFun := transverse a q
    map_add' := by intros; simp [transverse]; ring
    map_smul' := by intros; simp [transverse]; ring }
  let n := localLength L a q v
  let P := v.maximalIdeal.asIdeal ^ n
  obtain ⟨e⟩ := local_presentation v n
  refine ⟨e.toLinearMap.comp ((Ideal.Quotient.mkₐ (𝓞 K) P).toLinearMap.comp D),
    e.surjective.comp ((Ideal.Quotient.mkₐ_surjective (𝓞 K) P).comp (transverse_onto K hc)), ?_⟩
  intro y
  change e (Ideal.Quotient.mk P (transverse a q y)) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem, denominator_kernel hc he v y]

end RankTwoFiniteImages

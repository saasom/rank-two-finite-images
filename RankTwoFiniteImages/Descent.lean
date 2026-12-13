module
public import RankTwoFiniteImages.Inversion
public import RankTwoFiniteImages.Coefficients
import Mathlib.Analysis.Complex.ExponentialBounds
public import EffectiveGranville.Statement
import Solution
/-! All-height descent with an integer-only majorant after the reciprocal tolerance. -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Real Polynomial
open EffectiveGranville (granvilleCutoff effective_granville_additive)
open EffectiveGranville.Bounds (S k Q n)

theorem exp_bound {x : ℝ} {b : ℕ} (h : x ≤ b) : exp x ≤ ((3^b : ℕ):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine (exp_le_exp.mpr h).trans ?_
  simpa using pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le b

theorem cutoff_bound (d t : ℕ) : granvilleCutoff d t ≤ tower d t := by
  let B : ℕ := 2^(2 * 3^(3^(3^(S d t))))
  have hk : k d t ≤ B := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (exp_bound (exp_bound (exp_bound le_rfl))) (by norm_num)
  have hn : n d t ≤ (B^2)^2 * 3^B :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hk _) _)
      (Nat.ceil_le.mpr (exp_bound (Nat.cast_le.mpr hk)))
  exact exp_bound (exp_bound (Nat.cast_le.mpr hn))

theorem absorb {d g L D M X N A R T η : ℝ}
    (hd : 0 ≤ d) (hl : 0 ≤ L) (hD : 0 ≤ D) (hr : 0 ≤ R) (ht : R ≤ T)
    (hη : 0 < η)
    (upper : g ≤ (d-2)*X + d*L + (d-1)*log 2)
    (lower : X ≤ g + 5*L + 2*log 2)
    (coeff : A ≤ 1 + d*(L+log 2))
    (rad : N-M ≤ D)
    (gr : (d-2-η/(1+η))*X < N + d*A*R) :
    g ≤ (1+η)*M + (1+η)*(8+2*d+d*(1+2*d)*T)*(1+L+D) := by
  let B := 1+L+D
  let ε := η/(1+η)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := (div_le_one (by positivity : 0 < 1+η)).mpr (by linarith)
  have hb : 1 ≤ B := by unfold B; linarith
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h0 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hL : L + log 2 ≤ B := by unfold B; linarith
  have ha : A ≤ (1+2*d)*B := by nlinarith [mul_le_mul_of_nonneg_left hL hd]
  have ha' : d*A*R ≤ d*((1+2*d)*B)*T :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha hd) ht hr (by
      have : 0 ≤ B := by linarith
      positivity)
  have hx : ε*X ≤ ε*g + 5*B := by
    have h : X ≤ g + 5*B := by unfold B; linarith
    nlinarith [mul_le_mul_of_nonneg_left h he.le, mul_le_mul_of_nonneg_right he' (show 0 ≤ B by linarith)]
  have aux : g ≤ M + ε*g + (8+2*d+d*(1+2*d)*T)*B := by
    have hd' : D ≤ B := by unfold B; linarith
    change (d-2-ε)*X < _ at gr
    linarith only [upper,gr,rad,ha',hx,hd',h0,hb,mul_le_mul_of_nonneg_left hL hd,
      mul_nonneg hd (show 0 ≤ B by linarith)]
  have e : (1+η)*ε = η := mul_div_cancel₀ _ (by positivity)
  unfold B at aux
  linarith only [mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ 1+η),
    congrArg (fun z => z*g) e]

variable {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  {L : Fin m → K × K} {c : K} {f : ℤ[X]} {a q : ℤ}

theorem rank2_intrinsic_finite_image_inequality (s : Split f L c) (hc : IsCoprime a q)
    (hx : value f m a q ≠ 0) (η : ℝ) (hη : 0 < η) :
    plane L a q ≤ (1+η) * cost L a q (value f m a q).natAbs +
      constant m η * (1 + rowHeight L + disc K) := by
  have hd : 0 ≤ disc K := log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
  have hl := row_nn s
  rcases s.2.2.2.2.1.eq_or_lt with h|h
  · rw [two_plane s hx h.symm]
    have hn := cost_nonneg (ev_ne s hx) (value f m a q).natAbs
    unfold constant
    positivity
  have gr := effective_granville_additive f m s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
    (η/(1+η)) (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) a q hc hx
  exact absorb (Nat.cast_nonneg m) hl hd (exp_pos _).le (cutoff_bound m ⌈1/(η/(1+η))⌉₊)
    hη (plucker_upper s hx hc) (plucker_inverse s hx hc h) (coefficient_bound s)
    (rank2_finite_image_radical_comparison s hx).2 gr
end RankTwoFiniteImages

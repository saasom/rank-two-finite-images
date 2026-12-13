module
public import RankTwoFiniteImages.Radical
/-! A split prime cannot put both units of degree on one side. The norm of b−i,
with b the least residue, is strictly less than p². -/
@[expose] public section
noncomputable section
namespace RankTwoFiniteImages
open NumberField Real Finset
variable {K : Type} [Field K] [NumberField K] {i : K} {p a : ℕ} {v : FinitePlace K}

/-- The rows X, Y and X − iY left after omitting X + iY. -/
def triple (i : K) := ![((1,0) : K × K), (0,1), (1,-i)]
/-- Local weight of p assigned to the sign a − i when it vanishes modulo v. -/
def part (i : K) (a p : ℕ) (v : FinitePlace K) := if v (a-i) < 1 then -log (v p) else 0

omit [NumberField K] in
theorem quad (hi : i^2 = -1) (a : ℕ) : ((a : K)-i) * (a+i) = ↑(a^2+1 : ℕ) := by
  rw [mul_comm, ← sq_sub_sq, hi]
  push_cast
  ring

theorem diff_ne (hi : i^2 = -1) (a : ℕ) : (a : K)-i ≠ 0 :=
  left_ne_zero_of_mul ((quad hi a).trans_ne (Nat.cast_ne_zero.mpr (by positivity)))

theorem diff_le (hi : i^2 = -1) (v : FinitePlace K) (a : ℕ) : v (a-i) ≤ 1 := by
  have h := congrArg v hi
  rw [map_pow, map_neg_eq_map, map_one] at h
  rw [sub_eq_add_neg]
  apply (v.add_le _ _).trans
  rw [map_neg_eq_map]
  exact max_le (nat_le v a) (by nlinarith)

theorem log_diff (hi : i^2 = -1) (w : InfinitePlace K) (a : ℕ) :
    log (w (a-i)) = log ((a:ℝ)^2+1) / 2 := by
  have h : w.embedding i = Complex.I ∨ w.embedding i = -Complex.I :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [← map_pow, hi, map_neg, map_one, Complex.I_sq])
  have he : w (a-i) ^ 2 = (a:ℝ)^2+1 := by
    rw [← w.norm_embedding_eq, map_sub, map_natCast, Complex.sq_norm, Complex.normSq_apply]
    rcases h with h|h <;> simp [h, sq]
  rw [← he, log_pow]
  push_cast
  ring

theorem partial_bound (hi : i^2 = -1) (hd : Module.finrank ℚ K = 2)
    (s : Finset (FinitePlace K)) (b : ℕ) :
    ∑ v ∈ s, -log (v (b-i)) ≤ log ((b:ℝ)^2+1) := by
  classical
  let t := s ∪ (FinitePlace.hasFiniteMulSupport (diff_ne hi b)).toFinset
  have he := product_logs (diff_ne hi b) (s := t) (fun v hv =>
    mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hv))
  simp only [log_diff hi, ← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd] at he
  refine (sum_le_sum_of_subset_of_nonneg (t := t) subset_union_left
    (fun w _ _ => neg_nonneg.mpr (log_nonpos (apply_nonneg w _) (diff_le hi w b)))).trans ?_
  rw [← he]
  norm_num
  linarith

theorem dvd_bound (v : FinitePlace K) (h : p ∣ a) : v a ≤ v p := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,map_mul]
  exact mul_le_of_le_one_right (apply_nonneg _ _) (nat_le v _)

theorem not_both (_hi : i^2 = -1) (ha : Even a) (hp : p.Prime) (hv : v ∈ above K p)
    (hd : p ∣ a^2+1) (h : v (a-i) < 1) : ¬ v (a+i) < 1 := by
  intro h'
  have hh : v ((2*a : ℕ) : K) < 1 := by
    rw [show ((2*a : ℕ) : K) = (a-i)+(a+i) by push_cast; ring]
    exact (v.add_le _ _).trans_lt (max_lt h h')
  have e := (small_nat hp hv _).mp hh
  have d := (hp.dvd_mul.mp e).elim (fun d => d.trans (even_iff_two_dvd.mp ha)) id
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_pow d (by decide : 2 ≠ 0))).mpr hd))

theorem assigned (hi : i^2 = -1) (ha : Even a) (hp : p.Prime) (hv : v ∈ above K p)
    (hd : p ∣ a^2+1) (h : v (a-i) < 1) : v (a-i) ≤ v p := by
  have hh : v (a+i) ≤ 1 := by simpa using diff_le (i := -i) (by rw [neg_sq,hi]) v a
  have he := dvd_bound v hd
  rw [← quad hi, map_mul, hh.eq_of_not_lt (not_both hi ha hp hv hd h), mul_one] at he
  exact he

theorem part_le (hi : i^2 = -1) (ha : Even a) (hp : p.Prime) (hv : v ∈ above K p)
    (hd : p ∣ a^2+1) : part i a p v ≤ -log (v (↑(a % p)-i)) := by
  unfold part
  split
  · rename_i h
    apply neg_le_neg
    apply log_le_log (FinitePlace.pos_iff.mpr (diff_ne hi _))
    have he := congrArg (Nat.cast : ℕ → K) (Nat.mod_add_div a p)
    push_cast at he
    rw [show (↑(a%p) : K) - i = (a-i) + -(↑p * ↑(a/p)) by linear_combination he]
    apply (v.add_le _ _).trans
    rw [map_neg_eq_map,map_mul]
    exact max_le (assigned hi ha hp hv hd h)
      (mul_le_of_le_one_right (apply_nonneg _ _) (nat_le v _))
  · exact neg_nonneg.mpr (log_nonpos (apply_nonneg _ _) (diff_le hi v _))

theorem one_side (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (ha : Even a) (hp : p.Prime) (hd : p ∣ a^2+1) :
    (∑ v ∈ above K p, part i a p v) ≤ log p := by
  have h := (sum_le_sum (s := above K p) fun _ hv => part_le hi ha hp hv hd).trans
    (partial_bound hi hK _ _)
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have ht : log ((↑(a%p):ℝ)^2+1) < 2*log p := by
    have h1 : a%p+1 ≤ p := Nat.mod_lt a hp.pos
    have h2 := hp.one_lt
    have h3 : (a%p)^2+1 < p^2 := by
      generalize a % p = b at h1 ⊢
      nlinarith [Nat.mul_le_mul_right (p+b) h1]
    have := log_lt_log (by positivity : 0 < (↑(a%p):ℝ)^2+1)
      (by exact_mod_cast h3 : (↑(a%p):ℝ)^2+1 < (p:ℝ)^2)
    simpa [log_pow] using this
  let n (v : FinitePlace K) := if v (a-i) < 1 then ram v * res v else 0
  have eq : ∑ v ∈ above K p, part i a p v = (↑(∑ v ∈ above K p, n v):ℝ) * log p := by
    rw [Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun v hv => ?_
    unfold part n
    split <;> simp [weight hp hv, step_eq hp hv, mul_assoc]
  rw [eq] at h ⊢
  have hn : (∑ v ∈ above K p, n v) < 2 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (h.trans_lt ht) hl.le)
  exact mul_le_of_le_one_left hl.le (by exact_mod_cast Nat.le_of_lt_succ hn)

theorem side_eq (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (ha : Even a) (hp : p.Prime) (hd : p ∣ a^2+1) :
    ∑ v ∈ above K p, part i a p v = log p := by
  have e : ∑ v ∈ above K p, (part i a p v + part (-i) a p v) = 2 * log p := by
    have w := weights K hp
    rw [hK, Nat.cast_ofNat] at w
    rw [← w]
    apply sum_congr rfl
    intro v hv
    unfold part
    rw [sub_neg_eq_add]
    have h := (small_nat hp hv _).mpr hd
    rw [← quad hi, map_mul] at h
    split
    · rename_i h'
      simp [not_both hi ha hp hv hd h']
    · rename_i h'
      have lt : v (a+i) < 1 := by
        by_contra! hh
        exact h.not_ge (one_le_mul_of_one_le_of_one_le (le_of_not_gt h') hh)
      simp [lt]
  rw [sum_add_distrib] at e
  linarith [one_side hi hK ha hp hd, one_side (i := -i) (by rw [neg_sq,hi]) hK ha hp hd]

theorem clip_a (v : FinitePlace K) (h : p ∣ a) (ha : 0 < a) (i : K) :
    clip (triple i) a 1 p v = -log (v p) := by
  rw [clip,min_eq_right_iff]
  refine le_trans ?_ (le_sup' (fun j => contact v (triple i j) a 1) (mem_univ 0))
  simpa [contact, size, ev, triple] using
    neg_le_neg (log_le_log (FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr ha.ne')) (dvd_bound v h))

theorem away (hp : p.Prime) (hd : p ∣ a^2+1) : ¬p ∣ a :=
  fun h => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_pow h (by decide : 2 ≠ 0))).mpr hd))

theorem clip_quad (hi : i^2 = -1) (ha : Even a) (hp : p.Prime) (hv : v ∈ above K p)
    (hd : p ∣ a^2+1) : clip (triple i) a 1 p v = part i a p v := by
  have va := (nat_le v a).eq_of_not_lt ((small_nat hp hv a).not.mpr (away hp hd))
  have vi : v.val i ≤ 1 := by simpa [FinitePlace.coe_apply] using diff_le hi v 0
  have eq : contact v (triple i 2) a 1 = -log (v (a-i)) := by
    simp [contact, size, ev, triple, sub_eq_add_neg, max_eq_left vi, FinitePlace.coe_apply]
  unfold part
  split
  · rename_i h
    rw [clip,min_eq_right_iff]
    refine le_trans ?_ (le_sup' (fun j => contact v (triple i j) a 1) (mem_univ 2))
    rw [eq]
    exact neg_le_neg (log_le_log (FinitePlace.pos_iff.mpr (diff_ne hi _)) (assigned hi ha hp hv hd h))
  · rename_i h
    rw [(diff_le hi v a).eq_of_not_lt h, log_one, neg_zero] at eq
    have h0 (j) : contact v (triple i j) a 1 = 0 := by
      fin_cases j
      · simpa [contact, size, ev, triple] using congrArg log va
      · simp [contact, size, ev, triple]
      · exact eq
    simp [clip, h0, (weight_pos hp hv).le]

theorem disj (a : ℕ) : Disjoint a.primeFactors (a^2+1).primeFactors := by
  apply disjoint_left.mpr
  intro p h h'
  exact away (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h')
    (Nat.dvd_of_mem_primeFactors h)

theorem gaussian_sublist_exact_formula (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (ha : 0 < a) (he : Even a) :
    gaussianCost i a = logRad a + 1/2 * logRad (a^2+1) := by
  change cost (triple i) a 1 _ = _
  rw [cost, Nat.primeFactors_mul ha.ne' (by positivity), sum_union (disj a), logs, logs]
  have e (p : ℕ) (h : p ∈ a.primeFactors) :
      ∑ v ∈ above K p, clip (triple i) a 1 p v = Module.finrank ℚ K * log p := by
    rw [← weights K (Nat.prime_of_mem_primeFactors h)]
    exact sum_congr rfl fun _ _ => clip_a _
      (Nat.dvd_of_mem_primeFactors h) ha i
  have e' (p : ℕ) (h : p ∈ (a^2+1).primeFactors) :
      ∑ v ∈ above K p, clip (triple i) a 1 p v = log p := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    rw [← side_eq hi hK he hp hd]
    exact sum_congr rfl fun _ hv => clip_quad hi he hp hv hd
  rw [sum_congr rfl e, sum_congr rfl e', ← mul_sum, hK, Nat.cast_ofNat]
  ring

theorem gaussian_sublist_unbounded_deficit (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (M : ℝ) : ∃ a : ℕ, 0 < a ∧ Even a ∧
      logRad (a*(a^2+1)) - gaussianCost i a > M := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (2*M))
  let a := 2 * ∏ n ∈ (range (N+1)).filter Nat.Prime, n
  have ha : 0 < a := mul_pos (by decide)
    (prod_pos fun n hn => (mem_filter.mp hn).2.pos)
  have he : Even a := even_two_mul _
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show a^2+1 ≠ 1 by nlinarith)
  have hn : N < p := by
    by_contra! h
    exact away hp hd (dvd_mul_of_dvd_right (dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)) 2)
  have hl := log_lt_log (exp_pos _) (hN.trans (Nat.cast_lt.mpr hn))
  rw [log_exp] at hl
  have hm : log p ≤ logRad (a^2+1) := by
    rw [logs]
    exact single_le_sum (f := fun n : ℕ => log (n:ℝ)) (fun _ h => (logp h).le)
      (Nat.mem_primeFactors.mpr ⟨hp,hd,by positivity⟩)
  refine ⟨a,ha,he,?_⟩
  rw [gaussian_sublist_exact_formula hi hK ha he, logs, Nat.primeFactors_mul ha.ne' (by positivity),
    sum_union (disj a), ← logs, ← logs]
  linarith

/-- A prime of the quadratic value splits into two degree-one places. Exactly
one of them sees the retained linear factor, even at high prime powers. -/
theorem gaussian_split (hi : i^2 = -1) (hK : Module.finrank ℚ K = 2)
    (ha : Even a) (hp : p.Prime) (hd : p ∣ a^2+1) :
    p ≠ 2 ∧ (above K p).card = 2 ∧
      (∀ v ∈ above K p, ram v * res v = 1) ∧
      ((above K p).filter fun v => v (a-i) < 1).card = 1 := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have unit {j : K} (hj : j^2 = -1) (v : FinitePlace K) (hv : v ∈ above K p)
      (h : v (a-j) < 1) : ram v * res v = 1 := by
    have h1 : part j a p v ≤ log p := by
      rw [← side_eq hj hK ha hp hd]
      exact single_le_sum (f := part j a p) (fun w hw => by
        unfold part
        split
        · exact (weight_pos hp hw).le
        · exact le_rfl) hv
    rw [part,ite_eq_left h,weight hp hv,step_eq hp hv,← mul_assoc,← Nat.cast_mul] at h1
    have h2 : ((ram v * res v : ℕ):ℝ) ≤ 1 :=
      le_of_mul_le_mul_right (by rwa [one_mul]) hl
    exact le_antisymm (by exact_mod_cast h2) (Nat.one_le_iff_ne_zero.mpr
      (mul_pos (ram_pos v) (res_pos v)).ne')
  have u (v : FinitePlace K) (hv : v ∈ above K p) : ram v * res v = 1 := by
    by_cases h : v (a-i) < 1
    · exact unit hi v hv h
    apply unit (j := -i) (by rw [neg_sq,hi]) v hv
    rw [sub_neg_eq_add]
    have h' := (small_nat hp hv _).mpr hd
    rw [← quad hi, map_mul] at h'
    exact lt_of_not_ge fun h'' => h'.not_ge (one_le_mul_of_one_le_of_one_le (le_of_not_gt h) h'')
  have w (v : FinitePlace K) (hv : v ∈ above K p) : -log (v p) = log p := by
    rw [weight hp hv,step_eq hp hv,← mul_assoc,← Nat.cast_mul,u v hv,Nat.cast_one,one_mul]
  refine ⟨fun h => away hp hd (h.symm ▸ even_iff_two_dvd.mp ha),?_,u,?_⟩
  · have t := weights K hp
    rw [sum_congr rfl w, sum_const, nsmul_eq_mul, hK] at t
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hl.ne' t)
  · have t := side_eq hi hK ha hp hd
    unfold part at t
    rw [← sum_filter, sum_congr rfl (fun v hv => w v (mem_filter.mp hv).1),
      sum_const,nsmul_eq_mul] at t
    exact_mod_cast (mul_right_cancel₀ hl.ne' (t.trans (one_mul _).symm))
end RankTwoFiniteImages

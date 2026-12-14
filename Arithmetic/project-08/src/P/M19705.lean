module
public import P.M22951
public import P.M65979
public import P.M45196

@[expose] public section

namespace w387988.w445438

open w351061 w387988 IsDedekindDomain NumberField Real Module

section w930170

variable {K : Type} [Field K] [NumberField K]

theorem w094742 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-w698702 v x) := by
  rw [w698702, neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr hx

theorem w241310 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 v (x * y) = w698702 v x + w698702 v y := by
  rw [w698702, w698702, w698702, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hy)]
  ring

theorem w747972 (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    w698702 v x⁻¹ = -w698702 v x := by
  rw [w698702, w698702, map_inv₀, WithZero.log_inv]

theorem w028879 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 v (x / y) = w698702 v x - w698702 v y := by
  rw [div_eq_mul_inv, w241310 v hx (inv_ne_zero hy), w747972]
  ring

theorem w978745 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    w698702 v (x ^ n) = n * w698702 v x := by
  induction n with
  | zero => simp [w698702]
  | succ n ih =>
    rw [pow_succ, w241310 v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem v491841 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = 1 ↔ w698702 v x = 0 := by
  rw [w094742 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

theorem v559863 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x ≤ 1 ↔ 0 ≤ w698702 v x := by
  rw [w094742 v hx, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

theorem w635048 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    1 < v.valuation K x ↔ w698702 v x < 0 := by
  rw [w094742 v hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos]

theorem w092171 (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ w698702 v (n : K) := by
  rw [← v559863 v (Nat.cast_ne_zero.mpr hn)]
  have := v.valuation_le_one (K := K) (n : 𝓞 K)
  simpa using this

theorem w655787 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x - y ≠ 0) : min (w698702 v x) (w698702 v y) ≤ w698702 v (x - y) := by
  have h := Valuation.map_sub (v.valuation K) x y
  rw [w094742 v hx, w094742 v hy, w094742 v hxy] at h
  rcases le_max_iff.mp h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega


theorem w162044 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-w698702 v x) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', w094742 v hx,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, zpow_neg]
  push_cast
  rfl

theorem w841836 (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem w974022 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    posLog (FinitePlace.mk v x) = max 0 (-(w698702 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [w162044 v hx, Real.posLog, Real.log_zpow,
    max_mul_of_nonneg _ _ (w841836 v).le, zero_mul]
  push_cast
  rfl

theorem w733278 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    log (FinitePlace.mk v x) = -(w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [w162044 v hx, Real.log_zpow]
  push_cast
  ring

theorem w073687 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0)
    (h : v.valuation K x = 1) : FinitePlace.mk v x = 1 := by
  rw [w162044 v hx, (v491841 v hx).mp h, neg_zero, zpow_zero]

theorem w629460 (f : ℝ → ℝ) (hf : f 1 = 0) {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ᶠ w : FinitePlace K, f (w x) = ∑ v ∈ T, f (FinitePlace.mk v x) := by
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
  by_contra h
  exact w573381 (by
    change f (FinitePlace.mk v x) = 0
    rw [w073687 v hx (by by_contra h'; exact h (hT v h')), hf])

theorem w927805 {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∏ᶠ w : FinitePlace K, w x = ∏ v ∈ T, FinitePlace.mk v x := by
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v w573381 => ?_
  by_contra h
  exact w573381 (by
    change FinitePlace.mk v x = 1
    exact w073687 v hx (by by_contra h'; exact h (hT v h')))

theorem w247412 (f : ℝ → ℝ) (x : K) :
    ∑ σ : K →+* ℂ, f ‖σ x‖ = ∑ w : InfinitePlace K, (w.mult : ℝ) * f (w x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f (w x)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro σ hσ
  rw [← (Finset.mem_filter.mp hσ).2]
  rfl

theorem w517344 {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    Height.logHeight₁ x = ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(w698702 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [NumberField.logHeight₁_eq, w247412,
    w629460 posLog Real.posLog_one hx T hT]
  congr 1
  exact Finset.sum_congr rfl fun v _ => w974022 v hx

theorem w259763 {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, max 0 (w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      finrank ℚ K * ht x := by
  have hT' : ∀ v, v.valuation K x⁻¹ ≠ 1 → v ∈ T := fun v h =>
    hT v (by rwa [map_inv₀, ne_eq, inv_eq_one] at h)
  have h := w517344 (inv_ne_zero hx) T hT'
  rw [Height.logHeight₁_inv] at h
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', h]
  simp only [w747972, Int.cast_neg, neg_neg]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (σ : K →+* ℂ) _ =>
    Real.posLog_nonneg (x := ‖σ x⁻¹‖)]

theorem w057908 {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(w698702 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) =
      finrank ℚ K * ht x := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', w517344 hx T hT]

theorem w345795 {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, (w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : K →+* ℂ, log ‖σ x‖ := by
  have h := prod_abs_eq_one (K := K) hx
  rw [w927805 hx T hT] at h
  have hw : ∀ w : InfinitePlace K, 0 < w x := fun w => w.pos_iff.mpr hx
  have hm : ∀ v ∈ T, 0 < FinitePlace.mk v x := fun v _ => FinitePlace.pos_iff.mpr hx
  have h2 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw w) _).ne'
    (Finset.prod_pos hm).ne', Real.log_prod (fun w _ => (pow_pos (hw w) _).ne'),
    Real.log_prod (fun v w573381 => (hm v w573381).ne')] at h2
  simp only [Real.log_pow] at h2
  rw [w247412]
  rw [Finset.sum_congr rfl fun v w573381 => w733278 v hx] at h2
  simp only [neg_mul, Finset.sum_neg_distrib] at h2
  linarith


theorem w964889 (P : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred P]
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, P v → v ∈ T) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : P v), log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ T, if P v then log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := T.filter P) fun {v} _ =>
    ⟨fun h => Finset.mem_filter.mpr ⟨hT v h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩,
    Finset.sum_filter]

theorem w644862 (n : ℕ) (hn : n ≠ 0) : ht (n : K) = log n := by
  have h := w602686 (F := K) (n : ℤ)
  push_cast at h
  rw [h, abs_of_nonneg (Nat.cast_nonneg _),
    max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)]

theorem w264418 (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p ≠ 0)
    (h : w698702 v (6 * p : K) = 0) : w698702 v (1728 : K) = 0 ∧ w698702 v (p : K) = 0 := by
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have e1 : (6 * p : K) ^ 6 = ((1728 : ℕ) : K) * ((27 * p ^ 6 : ℕ) : K) := by push_cast; ring
  have e2 : (6 * p : K) = ((6 : ℕ) : K) * (p : K) := by push_cast; ring
  have w911673 : (6 * p : K) ≠ 0 := mul_ne_zero (by norm_num) hp'
  have h1 := w978745 v w911673 6
  rw [e1, w241310 v (by norm_num) (Nat.cast_ne_zero.mpr (by positivity)), h] at h1
  have h2 := w241310 v (K := K) (x := ((6 : ℕ) : K)) (y := (p : K)) (by norm_num) hp'
  rw [← e2, h] at h2
  have a := w092171 v (K := K) (n := 1728) (by norm_num)
  have b := w092171 v (K := K) (n := 27 * p ^ 6) (by positivity)
  have c := w092171 v (K := K) (n := 6) (by norm_num)
  have d := w092171 v (K := K) (n := p) hp
  push_cast at a b c d h1 h2
  constructor <;> omega

end w930170

section w950587

variable {K : Type} [Field K] [NumberField K]

theorem w783246 {a b : ℝ} {p : ℕ} (hp : p ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (h : a ≤ (p : ℝ) ^ 300 * max 1 b ^ 3) : log a ≤ 300 * log p + 3 * posLog b := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hm : (0 : ℝ) < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ← Real.posLog_eq_log_max_one hb] at h1
  push_cast at h1
  linarith

theorem w250004 (k a b n y : ℤ) (hk : k = 2 ∨ k = 10) (t s c : ℤ)
    (ht : t = 3 * a - n) (hs : s = 2 * b - n) (hc : c = 24 * y - 2 * k * n) (w846707 : 0 ≤ t)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hpos : t ≠ 0 ∨ s ≠ 0)
    (w754179 : k = 10 → 3 ∣ n) : 24 ≤ 8 * t + 12 * s + c := by
  rcases hk with rfl | rfl
  · omega
  · have := w754179 rfl
    omega

theorem w470306 (c₄ c₆ D y J : K) (k p : ℕ) (hp : p.Prime) (hk : k = 2 ∨ k = 10)
    (hD : D ≠ 0) (hc₄ : c₄ ≠ 0) (w857313 : c₆ ≠ 0) (hy : y ≠ 0) (w513829 : J = c₄ ^ 3 / D)
    (hJ1 : J - 1728 = c₆ ^ 2 / D)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K),
      3 * min 0 (w698702 w J) - 144 * w698702 w (p : K) ≤ w698702 w (y ^ 24 / D ^ (2 * k)))
    (w075085 : ∀ σ : K →+* ℂ, ‖σ (y ^ 24 / D ^ (2 * k))‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ J‖ ^ 3)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w ∈ S, w698702 w (6 * p : K) = 0 ∧ 0 ≤ w698702 w J ∧
      (w698702 w J ≠ 0 ∨ w698702 w (J - 1728) ≠ 0) ∧ (k = 10 → (3 : ℤ) ∣ w698702 w D)) :
    24 * ∑ w ∈ S, log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank ℚ K * (23 * ht J + 12 * (log 1728 + log 2) + 444 * log p) := by
  classical
  have w632629 : J ≠ 0 := by rw [w513829]; exact div_ne_zero (pow_ne_zero 3 hc₄) hD
  have w365400 : J - 1728 ≠ 0 := by rw [hJ1]; exact div_ne_zero (pow_ne_zero 2 w857313) hD
  have hz : y ^ 24 / D ^ (2 * k) ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hD)
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1728 : (1728 : K) ≠ 0 := by norm_num
  set z := y ^ 24 / D ^ (2 * k) with w080598
  set T := S ∪ w241348 z ∪ w241348 J ∪ w241348 (J - 1728) ∪
    w241348 (p : K) with hT
  have w510844 : ∀ w, (w ∈ S ∨ w698702 w z ≠ 0 ∨ w698702 w J ≠ 0 ∨ w698702 w (J - 1728) ≠ 0 ∨
      w698702 w (p : K) ≠ 0) → w ∈ T := by
    intro w h
    simp only [hT, Finset.mem_union, w172054 hz, w172054 w632629,
      w172054 w365400, w172054 hp0, ne_eq, v491841 w hz,
      v491841 w w632629, v491841 w w365400, v491841 w hp0]
    tauto
  set l : HeightOneSpectrum (𝓞 K) → ℝ := fun w => log (Ideal.absNorm w.asIdeal : ℝ) with hl
  have w308160 : ∀ w, 0 ≤ l w := fun w => (w841836 w).le
  have key : ∀ w ∈ T, 24 * (if w ∈ S then l w else 0) ≤
      8 * (max 0 (w698702 w J : ℝ) * l w) + 12 * (max 0 (w698702 w (J - 1728) : ℝ) * l w) +
      (w698702 w z : ℝ) * l w + 3 * (max 0 (-(w698702 w J : ℝ)) * l w) +
      144 * ((w698702 w (p : K) : ℝ) * l w) := by
    intro w _
    have hl' := w308160 w
    have hf := hfin w
    have hpn := w092171 w (K := K) hp.ne_zero
    have w159613 : (3 * min 0 (w698702 w J) : ℤ) = -3 * max 0 (-w698702 w J) := by
      rcases le_total 0 (w698702 w J) with h | h
      · rw [min_eq_left h, max_eq_left (by omega)]; ring
      · rw [min_eq_right h, max_eq_right (by omega)]; ring
    have hbase : (0 : ℝ) ≤ (w698702 w z : ℝ) + 3 * max 0 (-(w698702 w J : ℝ)) +
        144 * (w698702 w (p : K) : ℝ) := by
      have : (0 : ℤ) ≤ w698702 w z + 3 * max 0 (-w698702 w J) + 144 * w698702 w (p : K) := by
        rw [w159613] at hf; omega
      exact_mod_cast this
    have m1 : (0 : ℝ) ≤ max 0 (w698702 w J : ℝ) := le_max_left _ _
    have w066881 : (0 : ℝ) ≤ max 0 (w698702 w (J - 1728) : ℝ) := le_max_left _ _
    split_ifs with hw
    · obtain ⟨w911673, hj0, w713276, w754179⟩ := hS w hw
      obtain ⟨w322000, op⟩ := w264418 w hp.ne_zero w911673
      have hs := w655787 w w632629 h1728 w365400
      rw [w322000] at hs
      have w195518 : w698702 w J = 3 * w698702 w c₄ - w698702 w D := by
        rw [w513829, w028879 w (pow_ne_zero 3 hc₄) hD, w978745 w hc₄]; push_cast; ring
      have w395605 : w698702 w (J - 1728) = 2 * w698702 w c₆ - w698702 w D := by
        rw [hJ1, w028879 w (pow_ne_zero 2 w857313) hD, w978745 w w857313]; push_cast; ring
      have w438876 : w698702 w z = 24 * w698702 w y - 2 * (k : ℤ) * w698702 w D := by
        rw [w080598, w028879 w (pow_ne_zero _ hy) (pow_ne_zero _ hD), w978745 w hy,
          w978745 w hD]
        push_cast; ring
      have w333658 : 0 ≤ w698702 w z := by
        rw [op, min_eq_left hj0] at hf; omega
      have hs0 : 0 ≤ w698702 w (J - 1728) := le_trans (le_min hj0 le_rfl) hs
      have g := w250004 (k : ℤ) (w698702 w c₄) (w698702 w c₆) (w698702 w D) (w698702 w y)
        (by rcases hk with h | h <;> simp [h]) (w698702 w J) (w698702 w (J - 1728)) (w698702 w z)
        w195518 w395605 w438876 hj0 hs0 w333658 w713276 (fun h => w754179 (by exact_mod_cast h))
      have w779923 : (24 : ℝ) ≤ 8 * (w698702 w J : ℝ) + 12 * (w698702 w (J - 1728) : ℝ) +
          (w698702 w z : ℝ) := by exact_mod_cast g
      have e1 : max 0 (w698702 w J : ℝ) = w698702 w J := max_eq_right (by exact_mod_cast hj0)
      have e2 : max 0 (w698702 w (J - 1728) : ℝ) = w698702 w (J - 1728) :=
        max_eq_right (by exact_mod_cast hs0)
      have w033666 : max 0 (-(w698702 w J : ℝ)) = 0 :=
        max_eq_left (by have : (0 : ℝ) ≤ w698702 w J := by exact_mod_cast hj0
                        linarith)
      have w574061 : (w698702 w (p : K) : ℝ) = 0 := by exact_mod_cast op
      rw [e1, e2, w033666, w574061]
      nlinarith [mul_le_mul_of_nonneg_right w779923 hl']
    · nlinarith [mul_nonneg hbase hl', mul_nonneg m1 hl', mul_nonneg w066881 hl']
  have hsum := Finset.sum_le_sum key
  have hST : S ⊆ T := fun w hw => w510844 w (Or.inl hw)
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hST] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have w527557 := w259763 w632629 T fun w h => w510844 w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, v491841 w w632629] at h))))
  have w923654 := w259763 w365400 T fun w h => w510844 w (Or.inr (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, v491841 w w365400] at h)))))
  have w785456 := w057908 w632629 T fun w h => w510844 w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, v491841 w w632629] at h))))
  have sZ := w345795 hz T fun w h => w510844 w (Or.inr (Or.inl
    (by rwa [ne_eq, v491841 w hz] at h)))
  have sp := w345795 hp0 T fun w h => w510844 w (Or.inr (Or.inr (Or.inr (Or.inr
    (by rwa [ne_eq, v491841 w hp0] at h)))))
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have w609610 : ∑ σ : K →+* ℂ, log ‖σ (p : K)‖ = finrank ℚ K * log p := by
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have w832984 : ∑ σ : K →+* ℂ, log ‖σ z‖ ≤
      finrank ℚ K * (300 * log p) + 3 * ∑ σ : K →+* ℂ, posLog ‖σ J‖ := by
    have := Finset.sum_le_sum fun (σ : K →+* ℂ) (_ : σ ∈ Finset.univ) =>
      w783246 hp.ne_zero (norm_pos_iff.mpr ((map_ne_zero σ).mpr hz)) (norm_nonneg _)
        (w075085 σ)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard] at this
    linarith
  have hsub := w727055 J (1728 : K)
  have w554984 : ht (1728 : K) = log 1728 := by
    have := w644862 (K := K) 1728 (by norm_num); push_cast at this; exact this
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have w117265 : finrank ℚ K * ht (J - 1728) ≤ finrank ℚ K * (ht J + log 1728 + log 2) := by
    rw [w554984] at hsub; exact mul_le_mul_of_nonneg_left hsub hd.le
  nlinarith [hsum, w527557, w923654, w785456, sZ, sp, w609610, w832984, w117265]

end w950587

section w233111

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Polynomial in
theorem w790041 {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L] :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  set z : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hp⟩
  have w811480 : algebraMap (𝓞 L) L z = IsCyclotomicExtension.zeta p F L := rfl
  have w042980 : z ^ p = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow, w811480, map_one]
    exact hζ.pow_eq_one
  have hint : IsIntegral (𝓞 F) z := IsIntegralClosure.isIntegral (𝓞 F) L z
  have hdvd : minpoly (𝓞 F) z ∣ X ^ p - 1 :=
    minpoly.isIntegrallyClosed_dvd hint (by simp [w042980])
  obtain ⟨g, hg⟩ := hdvd
  have hmem : aeval z (derivative (minpoly (𝓞 F) z)) ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal (𝓞 F) F L z
      (by rw [w811480]; exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  have w197245 := congrArg (fun q => aeval z (derivative q)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at w197245
  have h1 : (p : 𝓞 L) * z ^ (p - 1) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    have : aeval z (C (p : 𝓞 F) * X ^ (p - 1)) = (p : 𝓞 L) * z ^ (p - 1) := by simp
    rw [← this, map_mul, w197245]
    exact Ideal.mul_mem_right _ _ hmem
  have h2 : (p : 𝓞 L) = (p : 𝓞 L) * z ^ (p - 1) * z := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, w042980, mul_one]
  rw [h2]
  exact Ideal.mul_mem_right _ _ h1

open Polynomial in
theorem w918719 {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} F L] (v : HeightOneSpectrum (𝓞 F)) (w573381 : (p : 𝓞 F) ∉ v.asIdeal)
    {P : Ideal (𝓞 L)} (hP : P ∈ v.asIdeal.primesOver (𝓞 L)) : P.ramificationIdx (𝓞 F) = 1 := by
  have : P.IsPrime := hP.1
  have : P.LiesOver v.asIdeal := hP.2
  have hpos := Ideal.ramificationIdx_pos P (𝓞 F)
  have w053107 : P ^ P.ramificationIdx (𝓞 F) ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    exact Finset.dvd_prod_of_mem _ (by simpa using hP)
  by_contra w713276
  have h2 : 1 ≤ P.ramificationIdx (𝓞 F) - 1 := by omega
  have hd := pow_sub_one_dvd_differentIdeal_aux (𝓞 F) F L P hpos.ne' v.ne_bot w053107
  have hle : differentIdeal (𝓞 F) (𝓞 L) ≤ P :=
    Ideal.le_of_dvd ((pow_one P ▸ pow_dvd_pow P h2).trans hd)
  have hpP : (p : 𝓞 L) ∈ P := hle w790041
  apply w573381
  rw [Ideal.mem_of_liesOver P v.asIdeal]
  simpa using hpP

theorem w023157 {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L]
    (v : HeightOneSpectrum (𝓞 F)) (w573381 : v.valuation F (p : F) = 1) :
    ∑ w ∈ w222682 L {v}, Real.log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hv' : (p : 𝓞 F) ∉ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_eq_one_iff,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
    simpa using w573381
  have w428092 : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) = ∏ w ∈ w222682 L {v}, w.asIdeal := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    symm
    apply Finset.prod_nbij (fun w => w.asIdeal)
    · intro w hw
      obtain ⟨v', hv'', h⟩ := w306327.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      have hw' : w.asIdeal ∈ v'.asIdeal.primesOver (𝓞 L) := ⟨w.isPrime, ⟨h.symm⟩⟩
      exact Set.mem_toFinset.mpr hw'
    · intro a _ b _ h
      exact HeightOneSpectrum.ext h
    · intro P hP
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      refine ⟨⟨P, hP'.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP'⟩, ?_, rfl⟩
      exact w306327.mpr ⟨v, Finset.mem_singleton_self v, hP'.2.over.symm⟩
    · intro w hw
      obtain ⟨v', hv'', h⟩ := w306327.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      rw [w918719 v' hv' ⟨w.isPrime, ⟨h.symm⟩⟩, pow_one]
  have hnorm : Ideal.absNorm v.asIdeal ^ finrank F L =
      ∏ w ∈ w222682 L {v}, Ideal.absNorm w.asIdeal := by
    rw [← map_prod, ← w428092, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hpos : ∀ w ∈ w222682 L {v}, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have w747185 : (Ideal.absNorm v.asIdeal : ℝ) ^ finrank F L =
      ∏ w ∈ w222682 L {v}, (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast hnorm
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow, w747185]


theorem w134930 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) {x : F} (hx : x ≠ 0) :
    w698702 w (algebraMap F L x) = (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * w698702 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have e := HeightOneSpectrum.valuation_liesOver L v w x
  rw [w094742 v hx, w094742 w ((map_ne_zero _).mpr hx), ← WithZero.exp_nsmul,
    WithZero.exp_inj, nsmul_eq_mul] at e
  linarith

omit [NumberField F] in
theorem v689454 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot

omit [NumberField F] in
theorem w438924 (S : Finset (HeightOneSpectrum (𝓞 F)))
    (f : HeightOneSpectrum (𝓞 L) → ℝ) :
    ∑ w ∈ w222682 L S, f w = ∑ v ∈ S, ∑ w ∈ w222682 L {v}, f w := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, w306327, Finset.mem_singleton]
    constructor
    · rintro ⟨v, w573381, h⟩; exact ⟨v, w573381, v, rfl, h⟩
    · rintro ⟨v, w573381, v', rfl, h⟩; exact ⟨v', w573381, h⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro w ha hb
    simp only [w306327, Finset.mem_singleton, exists_eq_left] at ha hb
    exact hab (HeightOneSpectrum.ext (ha.symm.trans hb))

end w233111

end w387988.w445438

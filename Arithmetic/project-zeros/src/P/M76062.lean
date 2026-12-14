module
public import P.M19124
public import P.M33129
public import P.M00916

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

namespace w070225

theorem w112297 {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)} (hinj : Function.Injective (w877402 𝓔 N)) {w223642 : ℝ}
    (hR : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (w221876 : 0 ≤ w223642) :
    (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (2 * w223642 + 1) ^ (κ * (m + 1)) := by
  have hmem : ∀ x α, w877402 𝓔 N x α ∈ Finset.Icc (-⌊w223642⌋) ⌊w223642⌋ := by
    intro x α
    have h := hR x α
    rw [Finset.mem_Icc]
    constructor
    · have h1 : ((-(w877402 𝓔 N x α) : ℤ) : ℝ) ≤ w223642 := by
        have := neg_abs_le ((w877402 𝓔 N x α : ℤ) : ℝ)
        push_cast
        linarith
      have h2 : -(w877402 𝓔 N x α) ≤ ⌊w223642⌋ := Int.le_floor.mpr h1
      linarith
    · exact Int.le_floor.mpr (le_trans (le_abs_self _) h)
  let f : w799124 𝓔 N → (w536022 κ m → Finset.Icc (-⌊w223642⌋) ⌊w223642⌋) := fun x α => ⟨w877402 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have w194011 : Fintype.card (w536022 κ m) = κ * (m + 1) := by
    simp only [w536022, Fintype.card_prod, Fintype.card_fin]
  rw [w194011] at hc
  have hF0 : 0 ≤ ⌊w223642⌋ := Int.floor_nonneg.mpr w221876
  have h0 : 0 ≤ ⌊w223642⌋ + 1 - -⌊w223642⌋ := by omega
  have e : (((⌊w223642⌋ + 1 - -⌊w223642⌋).toNat : ℕ) : ℝ) = 2 * (⌊w223642⌋ : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    ring
  have hfl := Int.floor_le w223642
  have hc' : (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (((⌊w223642⌋ + 1 - -⌊w223642⌋).toNat : ℕ) : ℝ) ^ (κ * (m + 1)) := by
    exact_mod_cast hc
  rw [e] at hc'
  refine hc'.trans (pow_le_pow_left₀ ?_ (by linarith) _)
  have : (0 : ℝ) ≤ (⌊w223642⌋ : ℝ) := by exact_mod_cast hF0
  linarith

theorem w077116 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem w956413 (v : v617641) : (w364621 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [w364621]

end w070225

open w070225

theorem w214370 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : w883580.w178017} {sc : w816080} {g : w566519} {ε Θ : ℝ} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)} {ϖ : ℝ≥0}
      {R i₀ : ℕ},
    w111917 c sc g → w648824.w841544 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (w877402 𝓔 N) →
    (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (w648824.v670591 sc 7) := by
  refine ⟨5, 2, fun C c w522864 w009678 => ?_⟩
  intro w sc g ε Θ κ m N _ 𝓔 ϖ R i₀ w080981 w890153 hε hκ hm w263410 hΘ w641282 w671688 hϖ w209166 hRT hinj hB w587115 w665134
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w511562 : (0 : ℝ) < Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNe : (N : ℝ) ≤ Real.exp Θ := by
    calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log w595136).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.mpr w587115
  have w819175 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have w906346 : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ w819175 w641282 m
  have w428159 : (κ : ℝ) * m ≤ Θ ^ 2 := by
    rw [sq]; exact mul_le_mul w263410 hm hm0 w423507
  have w349738 : ((κ : ℝ) * m) ^ C ≤ (Θ ^ 2) ^ C := pow_le_pow_left₀ (by positivity) w428159 C
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    have a : 1 ≤ Real.exp Θ := Real.one_le_exp w423507
    have b : 1 ≤ Θ ^ m := one_le_pow₀ w650868
    have c' : 1 ≤ (Θ ^ 2) ^ C := one_le_pow₀ (one_le_pow₀ w650868)
    rw [hP]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C :=
        mul_le_mul (mul_le_mul a b zero_le_one (by linarith)) c' zero_le_one (by positivity)
  have w767589 : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ P := by
    rw [hP]
    exact mul_le_mul (mul_le_mul hNe w906346 (by positivity) (Real.exp_pos _).le) w349738 (by positivity)
      (by positivity)
  have w559366 := w112297 hinj hB (by positivity)
  have w657840 : (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (3 * P) ^ (κ * (m + 1)) :=
    w559366.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have w268732 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have w609656 : 0 ≤ Real.log Θ := Real.log_nonneg w650868
  have heq : Real.log (3 * P) = Real.log 3 + Θ + m * Real.log Θ + C * (2 * Real.log Θ) := by
    rw [hP, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_pow]
    · push_cast
      ring
    all_goals positivity
  have w006462 : Real.log (3 * P) ≤ 4 * Θ ^ 2 := by
    rw [heq]
    have w491648 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have h1 : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm w268732 w609656 w423507
    have h2 : (C : ℝ) * (2 * Real.log Θ) ≤ Θ * (2 * Θ) := mul_le_mul w641282 (by linarith) (by linarith) w423507
    have h3 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ w423507
    linarith
  have hcard : Real.log (Fintype.card (w799124 𝓔 N)) ≤ Θ ^ C := by
    rcases Nat.eq_zero_or_pos (Fintype.card (w799124 𝓔 N)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · have w842435 : (0 : ℝ) < Fintype.card (w799124 𝓔 N) := by exact_mod_cast hpos
      have h1 := Real.log_le_log w842435 w657840
      rw [Real.log_pow] at h1
      have hk : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        have hm1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have := mul_le_mul w263410 hm1 (by positivity) w423507
        linarith
      have w308160 : 0 ≤ Real.log (3 * P) := Real.log_nonneg (by linarith)
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P)       ≤ 8 * Θ ^ 4 := by
        calc ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P) ≤ 2      * Θ ^ 2 * (4 * Θ ^ 2) :=
              mul_le_mul hk w006462 w308160 (by positivity)
          _ = 8 * Θ ^ 4 := by ring
      have h5 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ w650868 w522864
      have w376869 : 8 * Θ ^ 4 ≤ Θ ^ 5 := by
        have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (by       positivity)
      linarith
  have hz : ∀ i : Fin 3, v477383.v974137 (w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 𝓔 N)))
      (Θ ^ C) (8 * m) 0 := by
    intro i
    have h := v477383.w171939 (w364621 (w071925 i))
      (w415244.w153229 (w := w) (w071925 i) (w877402 𝓔 N) hcard)
    refine v477383.w132258 h ?_ (by simp)
    have := mul_le_mul_of_nonneg_right (w956413 (w071925 i)) (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  have w869705 := g.w751549
  have w845218 : (0 : ℝ) < ϖ := by
    rw [hϖ]
    have := Real.exp_pos (i₀ * g.η)
    positivity
  have w041374 : 0 < ϖ := by exact_mod_cast w845218
  have w539097 := v477383.w361056 w999859 w077116 (by norm_num : 0 < 3) w041374 R hz
  have hΛ : ((3 : ℝ≥0) : ℝ) * (8 * m) ≤ 100 * m := by
    push_cast
    linarith
  have hT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ w650868 w009678).trans w671688
  have w216720 : (10000 : ℝ) ≤ sc.T := by
    have : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
    norm_num at this
    linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := by
    unfold w883580.w111917 w883580.w386538 at w080981
    exact w080981.2.2.2.1
  have he : ((3 : ℝ≥0) : ℝ) * (0 + 2 / (ϖ : ℝ)) ≤ w648824.v670591 sc 7 := by
    have w032394 : sc.T⁻¹ ≤ w648824.v670591 sc 7 := by
      unfold w648824.v670591
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w944431 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 w009678
    have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138; positivity)
    have w070453 : 2 / 5 * sc.T ^ 2 ≤ (ϖ : ℝ) := by
      rw [hϖ]
      have h1 : sc.T ^ 2 ≤ g.β := w944431.trans hβ
      have h2 := mul_le_mul_of_nonneg_left he1 w869705.le
      linarith
    have hinv : sc.T⁻¹ * sc.T ^ 2 = sc.T := by field_simp
    have h3 := mul_le_mul_of_nonneg_left w070453 (inv_nonneg.mpr w735590.le)
    have h4 : 2 / (ϖ : ℝ) ≤ 1 / 3 * sc.T⁻¹ := by
      rw [div_le_iff₀ w845218]
      linarith
    push_cast
    linarith
  exact v477383.w132258 (v477383.w712419 _ (v477383.w171939 3 w539097)) hΛ he

end w920300.v193216.w058697

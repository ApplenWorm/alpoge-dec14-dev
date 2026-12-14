module

public import P.M44073
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

namespace w387988

open IsDedekindDomain NumberField Real Module WeierstrassCurve

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma w956648 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-w698702 v x) := by
  rw [w698702, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma w780680 {x : F} (hx : x ≠ 0) (n : ℕ) :
    w601363 v x n ↔ (n : ℤ) ≤ w698702 v x := by
  rw [w601363, w956648 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma w830562 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 v (x * y) = w698702 v x + w698702 v y := by
  simp only [w698702, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma w690044 (x : F) (k : ℕ) : w698702 v (x ^ k) = k * w698702 v x := by
  simp only [w698702, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma w816070 (x : F) (k : ℤ) : w698702 v (x ^ k) = k * w698702 v x := by
  simp only [w698702, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private lemma w821131 (x : F) : w698702 v x⁻¹ = -w698702 v x := by
  simp only [w698702, map_inv₀, WithZero.log_inv]

private lemma w626468 (x : F) : w698702 v (-x) = w698702 v x := by
  simp only [w698702, Valuation.map_neg]

private lemma w092171 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ w698702 v (k : F) := by
  have h : v.valuation F (k : F) ≤ 1 := by
    simpa using v.valuation_le_one (K := F) (k : 𝓞 F)
  rw [w956648 v hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma w565938 : 0 ≤ w698702 v (6 : F) := by
  simpa using w092171 v 6 (by norm_num)

private lemma w847228 (k m : ℕ) (h : (k : F) * m = 6 ^ 12) :
    w698702 v (k : F) ≤ 12 * w698702 v (6 : F) := by
  have w911673 : (6 : F) ^ 12 ≠ 0 := by norm_num
  rw [← h] at w911673
  have hk : (k : F) ≠ 0 := left_ne_zero_of_mul w911673
  have hm : (m : F) ≠ 0 := right_ne_zero_of_mul w911673
  have e := congrArg (w698702 v) h
  rw [w830562 v hk hm, w690044] at e
  have := w092171 v m hm
  push_cast at e
  linarith

private lemma w101146 (x : F) : w601363 v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [w601363, Valuation.mem_integer_iff]

private lemma w107256 {W : WeierstrassCurve F} (h : w737083 v W) :
    w601363 v W.c₄ 0 ∧ w601363 v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [w101146] at h₁ h₂ h₃ h₄ h₆
  rw [w101146, w101146]
  let W₀ : WeierstrassCurve (v.valuation F).integer :=
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.Δ.2⟩

private lemma w636363 {W W' : WeierstrassCurve F} (hW' : w116968 v W W')
    (w870431 : W'.Δ ≠ 0) (h0 : 0 ≤ w698702 v W'.Δ) : (w029572 v W : ℤ) ≤ w698702 v W'.Δ := by
  have hmem : (w698702 v W'.Δ).toNat ∈
      {n : ℕ | ∃ W'', w116968 v W W'' ∧ ¬ w601363 v W''.Δ (n + 1)} := by
    refine ⟨W', hW', ?_⟩
    rw [w780680 v w870431]
    omega
  have := Nat.sInf_le hmem
  rw [← w029572] at this
  omega

end Local


private lemma w588674 {K : Type*} [Field K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {c : K} (hc : c ≠ 0) :
    let C : VariableChange K := ⟨(Units.mk0 c hc)⁻¹, 0, 0, 0⟩
    (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧ (C • W).a₄ = c ^ 4 * W.a₄ ∧
      (C • W).a₆ = c ^ 6 * W.a₆ ∧ (C • W).Δ = c ^ 12 * W.Δ := by
  intro C
  simp [C, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_Δ, h₁, h₂, h₃]

section Model

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma w963171 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    ∃ W', w116968 v W W' ∧ W'.Δ ≠ 0 ∧ 0 ≤ w698702 v W'.Δ ∧
      w698702 v W'.Δ ≤ 10 + 12 * w698702 v (6 : F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  obtain ⟨C₀, hC₀⟩ := W.exists_variableChange_isShortNF
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have w845218 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have w783453 : w698702 v ϖ = 1 := by simp [w698702, hϖ]
  have w407711 : ((C₀.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have w826227 : (C₀ • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ w407711) hΔ
  have e₄ : (C₀ • W).c₄ = -48 * (C₀ • W).a₄ := c₄_of_isShortNF (W := C₀ • W)
  have e₆ : (C₀ • W).c₆ = -864 * (C₀ • W).a₆ := c₆_of_isShortNF (W := C₀ • W)
  have w534402 : (C₀ • W).Δ = -16 * (4 * (C₀ • W).a₄ ^ 3 + 27 * (C₀ • W).a₆ ^ 2) :=
    Δ_of_isShortNF (W := C₀ • W)
  have f₄ : (C₀ • W).c₄ = ((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄ := variableChange_c₄ W C₀
  have f₆ : (C₀ • W).c₆ = ((C₀.u⁻¹ : Fˣ) : F) ^ 6 * W.c₆ := variableChange_c₆ W C₀
  obtain ⟨h₁, h₂, h₃⟩ := hC₀
  have hc : ∀ m : ℤ, (ϖ ^ m)⁻¹ ≠ 0 := fun m => inv_ne_zero (zpow_ne_zero m w845218)
  have w824485 : ∀ m : ℤ, w698702 v (ϖ ^ m)⁻¹ = -m := by
    intro m
    rw [w821131, w816070, w783453, mul_one]
  have w121828 : ∀ m : ℤ, w116968 v W
      ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) ↔
      w737083 v ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) := by
    intro m
    exact ⟨fun h => h.2, fun h => ⟨⟨_, (mul_smul _ _ _).symm⟩, h⟩⟩
  rcases hj with h4 | w911673
  · have w350645 : (C₀ • W).a₄ = 0 := by
      have : (-48 : F) * (C₀ • W).a₄ = 0 := by rw [← e₄, f₄, h4, mul_zero]
      simpa using this
    have w720244 : (C₀ • W).a₆ ≠ 0 := by
      intro h
      apply w826227
      rw [w534402, w350645, h]
      ring
    set m : ℤ := w698702 v (C₀ • W).a₆ / 6
    obtain ⟨s₁, s₂, s₃, s₄, s₆, w451307⟩ := w588674 (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have w458281 : W'.a₆ ≠ 0 := by
      rw [s₆]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) w720244
    have w939991 : w698702 v W'.a₆ = -6 * m + w698702 v (C₀ • W).a₆ := by
      rw [s₆, w830562 v (pow_ne_zero _ (hc m)) w720244, w690044, w824485]
      push_cast
      ring
    have w675198 : W'.Δ = -(((432 : ℕ) : F) * W'.a₆ ^ 2) := by
      rw [w451307, s₆, w534402, w350645]
      push_cast
      ring
    have w870431 : W'.Δ ≠ 0 := by
      rw [w675198]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ w458281))
    have w546415 : w698702 v W'.Δ = w698702 v ((432 : ℕ) : F) + 2 * w698702 v W'.a₆ := by
      rw [w675198, w626468, w830562 v (by norm_num) (pow_ne_zero _ w458281),
        w690044]
      push_cast
      ring
    have w338193 := w847228 v 432 5038848 (by norm_num)
    have w142228 := w092171 v 432 (by norm_num)
    refine ⟨W', (w121828 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, w870431, by omega, by omega⟩
    · rw [s₁]; simp [w601363]
    · rw [s₂]; simp [w601363]
    · rw [s₃]; simp [w601363]
    · rw [s₄, w350645, mul_zero]; simp [w601363]
    · rw [w780680 v w458281]
      omega
  · have w720244 : (C₀ • W).a₆ = 0 := by
      have : (-864 : F) * (C₀ • W).a₆ = 0 := by rw [← e₆, f₆, w911673, mul_zero]
      simpa using this
    have w350645 : (C₀ • W).a₄ ≠ 0 := by
      intro h
      apply w826227
      rw [w534402, w720244, h]
      ring
    set m : ℤ := w698702 v (C₀ • W).a₄ / 4
    obtain ⟨s₁, s₂, s₃, s₄, s₆, w451307⟩ := w588674 (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have w110434 : W'.a₄ ≠ 0 := by
      rw [s₄]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) w350645
    have w413218 : w698702 v W'.a₄ = -4 * m + w698702 v (C₀ • W).a₄ := by
      rw [s₄, w830562 v (pow_ne_zero _ (hc m)) w350645, w690044, w824485]
      push_cast
      ring
    have w675198 : W'.Δ = -(((64 : ℕ) : F) * W'.a₄ ^ 3) := by
      rw [w451307, s₄, w534402, w720244]
      push_cast
      ring
    have w870431 : W'.Δ ≠ 0 := by
      rw [w675198]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ w110434))
    have w546415 : w698702 v W'.Δ = w698702 v ((64 : ℕ) : F) + 3 * w698702 v W'.a₄ := by
      rw [w675198, w626468, w830562 v (by norm_num) (pow_ne_zero _ w110434),
        w690044]
      push_cast
      ring
    have w054065 := w847228 v 64 34012224 (by norm_num)
    have w709481 := w092171 v 64 (by norm_num)
    refine ⟨W', (w121828 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, w870431, by omega, by omega⟩
    · rw [s₁]; simp [w601363]
    · rw [s₂]; simp [w601363]
    · rw [s₃]; simp [w601363]
    · rw [w780680 v w110434]
      omega
    · rw [s₆, w720244, mul_zero]; simp [w601363]

end Model

section Conductor

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma w949814 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) (h0 : w029572 v W ≠ 0) : v405730 v W = 2 := by
  unfold v405730
  split_ifs with h1 h2
  · exact absurd h1 h0
  swap
  · rfl
  exfalso
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hnc⟩ := h2
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rcases hj with h4 | w911673
  · apply hnc
    rw [variableChange_c₄, h4, mul_zero]
    simp [w601363]
  · have w458281 : (C • W).c₆ = 0 := by rw [variableChange_c₆, w911673, mul_zero]
    have w870431 : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero     _ hu) hΔ
    have w060483 : (C • W).c₄ ≠ 0 := by
      intro h
      apply hnc
      rw [h]
      simp [w601363]
    obtain ⟨i₄, w224350⟩ := w107256      v hint
    rw [w780680 v w060483] at            i₄ hnc
    rw [w780680 v w870431] at            w224350
    have rel : (1728 : F) * (C • W).Δ    = (C • W).c₄ ^ 3 := by
      rw [c_relation, w458281]
      ring
    have e := congrArg (w698702 v) rel
    rw [w830562 v (by norm_num)          w870431, w690044] at e
    have w322000 : 0 ≤ w698702 v (1728 : F) := by
      simpa using w092171                v 1728 (by norm_num)
    have hle := w636363 v                ⟨⟨C, rfl⟩, hint⟩ w870431 (by simpa using w224350)
    push_cast at i₄ hnc w224350 e
    omega

private lemma w881425 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    (w029572 v W : ℤ) ≤ 5 * v405730 v W + 12 * w698702 v (6 : F) := by
  have w911673 := w565938 v
  by_cases h0 : w029572 v W = 0
  · rw [h0]
    push_cast
    omega
  · rw [w949814 v W hΔ hj h0]
    obtain ⟨W', hW', w870431, hpos, hle⟩ := w963171 v W hΔ hj
    have := w636363 v hW' w870431 hpos
    push_cast
    omega

end Conductor

section ProductFormula

variable {F : Type} [Field F] [NumberField F]

private lemma w569402 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma w756443 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ‖FinitePlace.embedding v x‖ =
      -((w698702 v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
  have w573381 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ w573381, NNReal.coe_zpow,
    Real.log_zpow, w569402 w573381, w698702]
  push_cast
  ring

private lemma w008484 :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (w698702 v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * Real.log 6 := by
  have w911673 : (6 : F) ≠ 0 := by norm_num
  have w990265 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (w698702 v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) =
      fun v => -Real.log ‖FinitePlace.embedding v (6 : F)‖ := by
    funext v
    rw [w756443 v w911673, neg_neg]
  have w728137 : ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      |(Algebra.norm ℚ (6 : F) : ℝ)|⁻¹ := by
    have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w (6 : F))
    rw [FinitePlace.prod_eq_inv_abs_norm w911673] at h
    push_cast at h
    rw [← h]
    exact finprod_congr fun v => FinitePlace.equivHeightOneSpectrum_symm_apply v (6 : F)
  have hnorm : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [w990265, finsum_neg_distrib, ← Real.log_finprod fun v =>
    norm_pos_iff.mpr ((map_ne_zero _).mpr w911673), w728137, hnorm, Real.log_inv, neg_neg]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_pow]

end ProductFormula

theorem w926989 : w716368 := by
  intro F _ _ W hΔ hj
  classical
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set n : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (w029572 v W : ℝ) * L v with hn
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (v405730 v W : ℝ) * L v with hf
  set o : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (w698702 v (6 : F) : ℝ) * L v with ho
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have w262360 : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  have w029106 : ∀ v, 0 ≤ f v := fun v => mul_nonneg (Nat.cast_nonneg _) (w262360 v)
  have w116903 : ∀ v, 0 ≤ o v := fun v =>
    mul_nonneg (Int.cast_nonneg (w565938 v)) (w262360 v)
  have w167635 : ∀ v, n v ≤ 5 * f v + 12 * o v := by
    intro v
    have h := w881425 v W hΔ hj
    have h' : (w029572 v W : ℝ) ≤ 5 * (v405730 v W : ℝ) + 12 * (w698702 v (6 : F) : ℝ) := by
      exact_mod_cast h
    simp only [hn, hf, ho]
    nlinarith [w262360 v]
  have hO : ∑ᶠ v, o v = finrank ℚ F * Real.log 6 := w008484
  have w137266 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have key : ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := by
    by_cases hfin : (Function.support n).Finite
    · have w503016 : (Function.support o).Finite := by
        by_contra h
        rw [finsum_of_infinite_support h] at hO
        exact (mul_pos hd w137266).ne' hO.symm
      have hsub : Function.support f ⊆ Function.support n := by
        intro v w573381
        simp only [Function.mem_support, hf, hn, ne_eq, mul_eq_zero, not_or] at w573381 ⊢
        refine ⟨fun h => w573381.1 ?_, w573381.2⟩
        have h0 : w029572 v W = 0 := by exact_mod_cast h
        simp [v405730, h0]
      set s := hfin.toFinset ∪ w503016.toFinset
      have en : ∑ᶠ v, n v = ∑ v ∈ s, n v :=
        finsum_eq_sum_of_support_subset n (by simp [s])
      have w160708 : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
        finsum_eq_sum_of_support_subset f (fun v w573381 => by simpa [s] using Or.inl (hsub w573381))
      have w430807 : ∑ᶠ v, o v = ∑ v ∈ s, o v :=
        finsum_eq_sum_of_support_subset o (by simp [s])
      rw [en, w160708, ← hO, w430807, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => w167635 v
    · rw [finsum_of_infinite_support hfin]
      have := finsum_nonneg w029106
      positivity
  unfold w072606 w372971
  rw [div_le_iff₀ hd]
  calc ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := key
    _ = (5 * ((∑ᶠ v, f v) / finrank ℚ F) + 12 * Real.log 6) * finrank ℚ F := by
      field_simp

end w387988

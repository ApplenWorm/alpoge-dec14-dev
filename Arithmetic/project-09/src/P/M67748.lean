module
public import P.M94209
public import P.M14929

public section

noncomputable section

namespace w439130.v861911.w063824

open _root_.Height AdmissibleAbsValues

namespace w739761

variable {F : Type} [Field F] [AdmissibleAbsValues F]

def w006820 (f : AbsoluteValue F ℝ → ℝ) : ℝ :=
  (archAbsVal.map f).prod * ∏ᶠ v : nonarchAbsVal (K := F), f v.val

theorem w985769 {f g : AbsoluteValue F ℝ → ℝ}
    (hf : (fun v : nonarchAbsVal (K := F) ↦ f v.val).HasFiniteMulSupport)
    (hg : (fun v : nonarchAbsVal (K := F) ↦ g v.val).HasFiniteMulSupport) :
    w006820 (fun v ↦ f v * g v) = w006820 f * w006820 g := by
  unfold w006820
  rw [Multiset.prod_map_mul, finprod_mul_distrib hf hg]
  ring

theorem w924193 {f : AbsoluteValue F ℝ → ℝ}
    (hf : (fun v : nonarchAbsVal (K := F) ↦ f v.val).HasFiniteMulSupport) (n : ℕ) :
    w006820 (fun v ↦ f v ^ n) = w006820 f ^ n := by
  simp only [w006820, Multiset.prod_map_pow]
  rw [← finprod_pow hf n, mul_pow]

theorem w947145 {u : F} (hu : u ≠ 0) : w006820 (fun v ↦ v u) = 1 :=
  product_formula hu

theorem w798112 {ι : Type} [Finite ι] {P : ι → F} {δ : ℕ} (h : P ≠ 0 ∨ δ = 0) :
    (fun v : nonarchAbsVal (K := F) ↦ (⨆ i, v.val (P i)) ^ δ).HasFiniteMulSupport ∧
      w006820 (fun v ↦ (⨆ i, v (P i)) ^ δ) = mulHeight P ^ δ := by
  rcases h with hP | rfl
  · have hfin := w408040.w064542.w386316 hP
    refine ⟨hfin.pow δ, ?_⟩
    rw [w924193 hfin, mulHeight_eq hP]
    rfl
  · refine ⟨by simp [Function.HasFiniteMulSupport], ?_⟩
    simp [w006820]

end w739761

open w739761

theorem w716125 : w739761 := by
  intro F _ _ L α β γ δ₁ δ₂ δ₃ ι κ₁ κ₂ κ₃ _ _ _ _ u w Z P₁ P₂ P₃ hL hu hw w512847 w075085 hnon
  have w476979 : ∀ v : AbsoluteValue F ℝ, 0 < ⨆ i, v (Z i) := fun v ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp w512847
    exact (v.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
  have hM : ∀ {κ : Type} (P : κ → F) (v : AbsoluteValue F ℝ), 0 ≤ ⨆ i, v (P i) := fun P v ↦
    Real.iSup_nonneg fun i ↦ v.nonneg _
  have hlhs : ∀ v : AbsoluteValue F ℝ, 0 < v u ^ α * (⨆ i, v (Z i)) ^ β := fun v ↦
    mul_pos (pow_pos (v.pos hu) _) (pow_pos (w476979 v) _)
  obtain ⟨v₀, hv₀⟩ := Multiset.card_pos_iff_exists_mem.mp (NumberField.totalWeight_pos F)
  have hnz : ∀ {κ : Type} (P : κ → F) (δ : ℕ), P = 0 → δ ≠ 0 → (⨆ i, v₀ (P i)) ^ δ = 0 := by
    intro κ P δ hP hδ
    subst hP
    simp [zero_pow hδ]
  have w824813 : P₁ ≠ 0 ∨ δ₁ = 0 := by
    by_contra! h
    have := w075085 v₀ hv₀
    rw [hnz P₁ δ₁ h.1 h.2] at this
    exact (hlhs v₀).not_ge (by simpa using this)
  have w704466 : P₂ ≠ 0 ∨ δ₂ = 0 := by
    by_contra! h
    have := w075085 v₀ hv₀
    rw [hnz P₂ δ₂ h.1 h.2] at this
    exact (hlhs v₀).not_ge (by simpa using this)
  have w430432 : P₃ ≠ 0 ∨ δ₃ = 0 := by
    by_contra! h
    have := w075085 v₀ hv₀
    rw [hnz P₃ δ₃ h.1 h.2] at this
    exact (hlhs v₀).not_ge (by simpa using this)
  obtain ⟨h₁f, h₁⟩ := w798112 w824813
  obtain ⟨h₂f, h₂⟩ := w798112 w704466
  obtain ⟨h₃f, h₃⟩ := w798112 w430432
  obtain ⟨w179284, w088749⟩ := w798112 (δ := β) (Or.inl w512847)
  have huf := (hasFiniteMulSupport (K := F) hu).pow α
  have hwf := (hasFiniteMulSupport (K := F) hw).pow γ
  have hrf := ((hwf.mul h₁f).mul h₂f).mul h₃f
  have hleft : w006820 (fun v ↦ v u ^ α * (⨆ i, v (Z i)) ^ β) = mulHeight Z ^ β := by
    rw [w985769 huf w179284, w924193 (hasFiniteMulSupport (K := F) hu), w947145 hu, w088749,
      one_pow, one_mul]
  have hright : w006820 (fun v ↦ v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ *
      (⨆ i, v (P₃ i)) ^ δ₃) = mulHeight P₁ ^ δ₁ * mulHeight P₂ ^ δ₂ * mulHeight P₃ ^ δ₃ := by
    rw [w985769 ((hwf.mul h₁f).mul h₂f) h₃f, w985769 (hwf.mul h₁f) h₂f, w985769 hwf h₁f,
      w924193 (hasFiniteMulSupport (K := F) hw), w947145 hw, h₁, h₂, h₃, one_pow, one_mul]
  have hA : (archAbsVal.map fun v ↦ v u ^ α * (⨆ i, v (Z i)) ^ β).prod ≤
      L ^ (archAbsVal (K := F)).card * (archAbsVal.map fun v ↦ v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ *
        (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃).prod := by
    refine (Multiset.prod_map_le_prod_map₀ _ (fun v ↦ L * (v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ *
      (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃)) (fun v _ ↦ (hlhs v).le)
      fun v w573381 ↦ by simpa only [mul_assoc] using w075085 v w573381).trans_eq ?_
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  have hN : ∏ᶠ v : nonarchAbsVal (K := F), v.val u ^ α * (⨆ i, v.val (Z i)) ^ β ≤
      ∏ᶠ v : nonarchAbsVal (K := F), v.val w ^ γ * (⨆ i, v.val (P₁ i)) ^ δ₁ * (⨆ i, v.val (P₂ i)) ^ δ₂ *
        (⨆ i, v.val (P₃ i)) ^ δ₃ :=
    finprod_le_finprod₀ (huf.mul w179284) (fun v ↦ (hlhs v.val).le) hrf fun v ↦ hnon v.val v.prop
  have w215448 : ∀ v : AbsoluteValue F ℝ, 0 ≤ v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ *
      (⨆ i, v (P₃ i)) ^ δ₃ := fun v ↦ by
    have := hM P₁ v; have := hM P₂ v; have := hM P₃ v; have := v.nonneg w
    positivity
  have key : mulHeight Z ^ β ≤
      L ^ (archAbsVal (K := F)).card * (mulHeight P₁ ^ δ₁ * mulHeight P₂ ^ δ₂ * mulHeight P₃ ^ δ₃) := by
    rw [← hleft, ← hright, w006820, w006820, ← mul_assoc]
    exact mul_le_mul hA hN (finprod_nonneg fun v ↦ (hlhs v.val).le)
      (mul_nonneg (pow_nonneg (by linarith) _) (Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
        exact w215448 v))
  have hcard : ((archAbsVal (K := F)).card : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have hH : ∀ {κ : Type} [Fintype κ] (P : κ → F), 0 < mulHeight P := fun P ↦ mulHeight_pos P
  have e₁ := pow_pos (hH P₁) δ₁
  have e₂ := pow_pos (hH P₂) δ₂
  have e₃ := pow_pos (hH P₃) δ₃
  have := Real.log_le_log (pow_pos (hH Z) β) key
  rw [Real.log_mul (pow_pos (by linarith) _).ne' (mul_pos (mul_pos e₁ e₂) e₃).ne',
    Real.log_mul (mul_pos e₁ e₂).ne' e₃.ne', Real.log_mul e₁.ne' e₂.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, hcard] at this
  simp only [logHeight]
  linarith

end w439130.v861911.w063824

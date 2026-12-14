module

public import P.M91130
public import P.M09247
public import P.M34069
public import P.M43701
public import P.M23067
public import P.M00916
public import P.M11926
public import P.M05341
public import P.M10658
public import P.M34013
public import P.M85940
public import P.M32773
public import P.M02316
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.v476997

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

theorem w879007 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : w889322 w (w502244.Box fun _ : w536022 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      v542217 y R' D o → v974137 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      w974681 sc (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322) e₁) →
      ∀ ζ₁ : ∀ α : w536022 κ m, w551197 w sc q₁ ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), (∀ α, w464626 (ζ₁ α)) →
        Le w961946 (v243971 1 (fun _ : w536022 κ m => q) y) (w889322.v361912 fun α => (ζ₁ α).tow889322) (e₁ + e + v670591 sc 9) := by
  obtain ⟨w561660, hC⟩ := w699070.w980157 hH
  obtain ⟨w308147, hF⟩ := w528585.w879337 hH
  refine ⟨max w561660 w308147, fun ce hce => ?_⟩
  obtain ⟨w591178, hC⟩ := hC ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cF, hF⟩ := hF ce (le_trans (le_max_right _ _) hce)
  refine ⟨0, max (max w591178 cF) 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS W q q₁ _ _ _ w556780 hqW w181936 hq₁ y R' D o U δ e₁ Λ e w513716 hD0 hD1 w116903
    w981542 hδ he₁ he w437587 w453616 w721042 w315701 w775088 w245098 w726839 hcell ζ₁ hζ₁
  have w772902 : w591178 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w216720 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
  have w786132 : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) hqW
  have w419573 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) w556780
  have w073561 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) w181936
  have w097741 : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (w073561.trans w786132)
  have w133437 : W ≤ N := by exact_mod_cast w419573
  obtain ⟨ζ, hζ⟩ := hC C c w772902 B x w sc h η ε Θ m κ kl w202795 N R hS W w097741 w133437
  obtain ⟨Q, w759951, w447747, w869645, w513829⟩ := hF C c hcF B x w sc h η ε Θ m κ kl w202795 N R hS W w419573
  haveI : NeZero Q := w759951
  have w285456 : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w285456
  have w462571 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 hc3) hS.w817031
  have w058641 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact w462571
  have w394628 : (m : ℝ) ≤ Θ := hS.w937904
  have w263410 : (κ : ℝ) ≤ Θ := hS.w592938
  have w498617 : 0 < κ := by
    rw [hS.w219194]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
    simp only [w536022, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w646646 : (0 : ℝ) < Fintype.card (w536022 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast w498617
    positivity
  have hσ : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ w058641
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul w263410 (by linarith) (by linarith) (by linarith)
    nlinarith
  have w399561 := w473597 (q' := fun _ : w536022 κ m => q) (q₁' := fun _ : w536022 κ m => q₁) y
    (w889322.v361912 fun α => (ζ α).tow889322) (hcell ζ hζ) w245098 hS.w350050 hσ (fun _ => w556780) (fun _ => w181936)
    (fun _ => le_trans w181936 w786132)
  have w063513 : (q₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left w216720 (Nat.cast_nonneg _)) (le_trans w181936 w786132)
  have w752278 := w852907 (q := fun _ : w536022 κ m => W) (q' := fun _ : w536022 κ m => q₁)
    (Q := fun _ : w536022 κ m => Q) (a := fun α : w536022 κ m => (w929785 m η (-(kl : ℤ)) α.2).w321324 h η)
    (fun _ => w063513) (fun _ => w447747) (fun _ => w869645) hS.w350050 hσ (fun α => (w513829 α).some) hζ hζ₁
  have h3 := w958393 w399561 w752278
  have w032394 := w061673.w138252 hS.w350050 w646646.le hσ w437587 w453616
  exact w879698 h3 (by linarith)

end w920300.Base.v476997

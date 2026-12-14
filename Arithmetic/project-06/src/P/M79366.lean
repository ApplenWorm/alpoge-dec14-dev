module
public import P.M51505

@[expose] public section

noncomputable section

namespace w439130.v262029.v131027.w297286

open w387988 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

def w187110 (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

lemma w005287 (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (γ : GL (Fin 2) ℝ) τ = w187110 γ τ := by
  simp [w187110, ModularGroup.denom_apply]

lemma w135744 (γ : SL(2, ℤ)) (τ : ℍ) : w187110 γ τ ≠ 0 := by
  rw [← w005287]
  exact denom_ne_zero _ τ

lemma w102548 (α β : SL(2, ℤ)) (τ : ℍ) :
    w187110 (α * β) τ = w187110 α (β • τ) * w187110 β τ := by
  have hβ := w135744 β τ
  have hz : ((β • τ : ℍ) : ℂ) * w187110 β τ = ((β 0 0 : ℤ) : ℂ) * τ + ((β 0 1 : ℤ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp only [w187110] at hβ ⊢
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    exact div_mul_cancel₀ _ hβ
  simp only [w187110, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul] at hz ⊢
  linear_combination (-((α 1 0 : ℤ) : ℂ)) * hz

lemma w734337 (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) (x : ℍ × ℂ) :
    w574761 γ F x = F (γ • x.1, x.2 / w187110 γ x.1) := rfl

lemma w354296 (F : ℍ × ℂ → ℂ) : w574761 1 F = F := by
  funext x
  simp [w734337, w187110]

lemma w807850 (α β : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) :
    w574761 (α * β) F = w574761 β (w574761 α F) := by
  funext x
  simp only [w734337, mul_smul, w102548, div_div, mul_comm]

end w439130.v262029.v131027.w297286

namespace w439130.v262029.v131027

open w387988 UpperHalfPlane Matrix CongruenceSubgroup w297286
open scoped MatrixGroups ModularForm

theorem w779365 : w297286 := by
  intro w725063 w345046 hInv w629000 N ι _ k g σ u hN hk w477261 hσ c₄ c₆ τ τ' μ μ' w245098 w768060
  have hstab : ∀ F ∈ w291090 k (fun i => g i), ∀ γ : SL(2, ℤ),
      w574761 γ F ∈ w291090 k (fun i => g i) ∧ (γ ∈ Gamma N → w574761 γ F = F) :=
    w345046 N ι k g hN w477261
  let B := w291090 k (fun i => g i)
  let action : MulSemiringAction SL(2, ℤ) B :=
    { smul := fun γ b => ⟨w574761 γ⁻¹ b, (hstab b b.2 γ⁻¹).1⟩
      one_smul := fun b => Subtype.ext (by
        change w574761 1⁻¹ (b : ℍ × ℂ → ℂ) = b
        rw [inv_one, w354296])
      mul_smul := fun α β b => Subtype.ext (by
        change w574761 (α * β)⁻¹ (b : ℍ × ℂ → ℂ) = w574761 α⁻¹ (w574761 β⁻¹ b)
        rw [_root_.mul_inv_rev, w807850])
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      smul_one := fun _ => rfl
      smul_mul := fun _ _ _ => rfl }
  have : SMulCommClass SL(2, ℤ) ℂ B := ⟨fun _ _ _ => rfl⟩
  have : NeZero N := ⟨by omega⟩
  have w239453 : ∀ (γ : SL(2, ℤ)) (b : B), ((γ • b : B) : ℍ × ℂ → ℂ) = w574761 γ⁻¹ b := fun _ _ => rfl
  obtain ⟨φ, hφ, w571617, w208378⟩ := w629000 N ι k g σ u τ μ hN hk hσ
  let ψ : B →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) (τ', μ')).comp B.val
  have hψ : ∀ b : B, ψ b = (b : ℍ × ℂ → ℂ) (τ', μ') := fun _ => rfl
  have w789389 : ∀ h ∈ Gamma N, ∀ b : B, h • b = b := fun h hh b =>
    Subtype.ext ((hstab b b.2 h⁻¹).2 (inv_mem hh))
  have w763468 : ∀ b : B, (∀ γ : SL(2, ℤ), γ • b = b) → φ b = ψ b := by
    intro b hb
    have hfix : ∀ γ : SL(2, ℤ), w574761 γ (b : ℍ × ℂ → ℂ) = b := fun γ => by
      simpa [w239453] using congrArg Subtype.val (hb γ⁻¹)
    have hmem := hInv N ι k g hN b b.2 hfix
    let s : Set B := {w196251 k (fun i => g i) (.inr 0), w196251 k (fun i => g i) (.inr 1)}
    have w102701 : B.val '' s = {w238596 4 ModularForm.E₄, w238596 6 ModularForm.E₆} := by
      simp [s, w196251, w022650]
    rw [← w102701, Algebra.adjoin_image] at hmem
    obtain ⟨c, hc, hcb⟩ := hmem
    have w787745 : c = b := Subtype.val_injective hcb
    subst w787745
    have hle : Algebra.adjoin ℂ s ≤ AlgHom.equalizer φ ψ := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl)
      · change φ _ = ψ _
        rw [w571617, hψ, ← w245098.2.1, w768060.2.1]
        simp [w196251, w022650, w238596]
      · change φ _ = ψ _
        rw [w208378, hψ, ← w245098.2.2, w768060.2.2]
        simp [w196251, w022650, w238596]
    exact hle hc
  obtain ⟨γ, hγ⟩ := w725063 SL(2, ℤ) (Gamma N) B φ ψ inferInstance w789389 w763468
  refine ⟨γ, fun i => ?_⟩
  have w107972 := hγ (γ⁻¹ • w196251 k (fun i => g i) (.inl (u i)))
  rw [smul_inv_smul, hφ, hψ, w239453, inv_inv, w734337] at w107972
  rw [w107972]
  simp only [w196251, w022650, Sum.elim_inl, w238596, ModularForm.SL_slash_apply, hk]
  rw [show denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ' =
      w187110 γ τ' from w005287 γ τ', _root_.zpow_neg, zpow_natCast, div_pow,
    div_eq_mul_inv]
  ring

end w439130.v262029.v131027

module
public import P.M09210

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace w970905

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem w974835 (φ : (Fin 3 → ZMod p) → ℂ) : w849359 ρ 1 φ = φ := by
  funext x
  simp only [w849359, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem w717581 (g : SL(2, ZMod p)) (c : ℂ) (φ : (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) : w849359 ρ g (fun y => c * φ y) x = c * w849359 ρ g φ x := by
  simp only [w849359, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem w448470 (g : SL(2, ZMod p)) : w849359 ρ g (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [w849359]

theorem w348890 (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (g : SL(2, ZMod p)) (c : ℂ)
    (γ : SL(2, ℤ)) (x : Fin 3 → ZMod p) (τ : ℍ) :
    ((fun τ => c * w849359 ρ g (fun y => F y τ) x) ∣[k] γ) τ =
      c * w849359 ρ g (fun y => (F y ∣[k] γ) τ) x := by
  simp only [ModularForm.SL_slash_apply, w849359, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

def w796686 (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (c : ℂ) (γ : SL(2, ℤ)) : Prop :=
  ∀ x τ, (F x ∣[k] γ) τ =
    c * w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

theorem w796686.mul (hm : w801394) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {c d : ℂ}
    {γ δ : SL(2, ℤ)} (hγ : w796686 ρ k F c γ) (hδ : w796686 ρ k F d δ) : w796686 ρ k F (c * d) (γ * δ) := by
  intro x τ
  have w990265 : F x ∣[k] γ = fun τ =>
      c * w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x :=
    funext (hγ x)
  rw [SlashAction.slash_mul, w990265, w348890]
  simp only [hδ _ τ, w717581, map_mul, hm p ρ]
  ring

theorem w796686.v308409 (hm : w801394) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {γ : SL(2, ℤ)}
    (hγ : w796686 ρ k F 1 γ) : w796686 ρ k F 1 γ⁻¹ := by
  intro x τ
  have w266882 : ∀ y, F y τ = w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) y := by
    intro y
    have w990265 : F y ∣[k] γ = fun τ =>
        1 * w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun z => F z τ) y :=
      funext (hγ y)
    have h1 : F y = (F y ∣[k] γ) ∣[k] γ⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [congrFun h1 τ, w990265, w348890, one_mul]
  rw [one_mul, show (fun y => F y τ) = w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) from funext w266882, ← hm p ρ, ← map_mul, inv_mul_cancel, map_one,
    w974835]

theorem w339982 : ModularGroup.S * ModularGroup.T * (ModularGroup.S * ModularGroup.T) *
    (ModularGroup.S * ModularGroup.T) = ModularGroup.S * ModularGroup.S := by
  decide

theorem w544254 : ModularGroup.S * ModularGroup.S * (ModularGroup.S * ModularGroup.S) = 1 := by
  decide

theorem v328374 (hm : w801394) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {C : ℂ}
    (w713276 : ∃ x τ, F x τ ≠ 0) (hT : w796686 ρ k F 1 ModularGroup.T) (hS : w796686 ρ k F C ModularGroup.S) :
    C = 1 := by
  obtain ⟨x₀, τ₀, h₀⟩ := w713276
  have hST := hS.mul ρ hm hT
  have h3 := (hST.mul ρ hm hST).mul ρ hm hST
  rw [w339982] at h3
  have h2 := hS.mul ρ hm hS
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (ModularGroup.S * ModularGroup.S)
    with hg
  have hinv : ∀ φ, w849359 ρ g (w849359 ρ g φ) = φ := by
    intro φ
    rw [← hm p ρ, hg, ← map_mul, w544254, map_one, w974835]
  obtain ⟨x, hx⟩ : ∃ x, w849359 ρ g (fun y => F y τ₀) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e := hinv (fun y => F y τ₀)
    rw [funext hcon, w448470] at e
    exact h₀ (congrFun e x₀).symm
  have e : C * 1 * (C * 1) * (C * 1) = C * C := mul_right_cancel₀ hx ((h3 x τ₀).symm.trans (h2 x τ₀))
  have w724196 : C ^ 2 * (C - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 w724196 with h | h
  · have hC : C = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
    have w579418 : F x₀ ∣[k] ModularGroup.S = 0 := funext fun τ => by rw [hS, hC, zero_mul]; rfl
    have w266882 : F x₀ = (F x₀ ∣[k] ModularGroup.S) ∣[k] ModularGroup.S⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [w579418, SlashAction.zero_slash] at w266882
    exact absurd (congrFun w266882 τ₀) h₀
  · exact sub_eq_zero.1 h

end w970905

open w970905 in
theorem w572775 (h : w801394) : w970905 := by
  intro p _ k ρ F C w713276 hT hS γ x τ
  have w864910 : w796686 ρ k F 1 ModularGroup.T := fun x τ => by rw [hT, one_mul]
  have w697152 : w796686 ρ k F C ModularGroup.S := hS
  obtain rfl := v328374 ρ h w713276 w864910 w697152
  have w264725 : ∀ γ : SL(2, ℤ), w796686 ρ k F 1 γ := by
    intro γ
    have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      simp [SpecialLinearGroup.SL2Z_generators]
    induction hmem using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact w697152
      · exact w864910
    | one =>
      intro x τ
      simp [w974835]
    | mul g g' _ _ hg hg' =>
      have w728137 := hg.mul ρ h hg'
      rwa [one_mul] at w728137
    | inv g _ hg => exact hg.v308409 ρ h
  rw [w264725 γ x τ, one_mul]

end w439130.v262029.v131027

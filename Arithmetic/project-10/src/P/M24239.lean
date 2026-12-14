module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def w822730 (Φ : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := Φ (γ • τ) - Φ τ

theorem w280491 {M N : ℕ} (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro γ hγ
  rw [Gamma0_mem] at hγ ⊢
  simpa using congrArg (ZMod.castHom h (ZMod M)) hγ

theorem w150612 {M N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro γ hγ
  rw [Gamma1_mem] at hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · have w860464 := congrArg (ZMod.castHom h (ZMod M)) h1
    rwa [map_intCast, map_one] at w860464
  · have h2' := congrArg (ZMod.castHom h (ZMod M)) h2
    rwa [map_intCast, map_one] at h2'
  · simpa using congrArg (ZMod.castHom h (ZMod M)) h3

theorem w214587 {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, w822730 Φ γ τ = w822730 Φ γ τ') {γ₁ : SL(2, ℤ)} (h₁ : γ₁ ∈ Γ)
    (γ₂ : SL(2, ℤ)) (τ : ℍ) : w822730 Φ (γ₁ * γ₂) τ = w822730 Φ γ₁ τ + w822730 Φ γ₂ τ := by
  have h := hΦ γ₁ h₁ (γ₂ • τ) τ
  simp only [w822730, mul_smul] at h ⊢
  linear_combination h

theorem w398141 {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, w822730 Φ γ τ = w822730 Φ γ τ') {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (n : ℤ)
    (τ : ℍ) : w822730 Φ (γ ^ n) τ = n * w822730 Φ γ τ := by
  have hinv : w822730 Φ γ⁻¹ τ = -w822730 Φ γ τ := by
    have h := w214587 hΦ hγ γ⁻¹ τ
    rw [mul_inv_cancel, show w822730 Φ 1 τ = 0 by simp [w822730]] at h
    linear_combination -h
  induction n using Int.induction_on with
  | zero => simp [w822730]
  | succ k ih =>
    rw [zpow_add_one, w214587 hΦ (zpow_mem hγ _), ih]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, w214587 hΦ (zpow_mem hγ _), ih, hinv]
    push_cast
    ring

theorem w889193 {Φ : ℍ → ℂ} {Γ H : Subgroup SL(2, ℤ)} (hH : H ≤ Γ)
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, w822730 Φ γ τ = w822730 Φ γ τ') {ι : Type*} (s : Finset ι)
    (g : ι → SL(2, ℤ)) (hg : ∀ i ∈ s, g i ∈ H) :
    ∃ g' ∈ H, ∀ τ : ℍ, w822730 Φ g' τ = ∑ i ∈ s, w822730 Φ (g i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem H, fun τ => by simp [w822730]⟩
  | @insert i s hi ih =>
    obtain ⟨g', hg', hτ⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hgi := hg i (Finset.mem_insert_self i s)
    refine ⟨g i * g', mul_mem hgi hg', fun τ => ?_⟩
    rw [w214587 hΦ (hH hgi), hτ, Finset.sum_insert hi]

end w387988

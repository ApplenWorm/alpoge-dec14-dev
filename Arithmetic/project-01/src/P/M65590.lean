import Mathlib
import P.M94773
import P.M63649
import P.M11101
import P.M31547
import P.M57080
import P.M85095

set_option autoImplicit false
namespace w810138

variable {g : ℕ}

private lemma w231131 (a b : v460876 g ℤ) : v886128 (a * b) = v886128 a * v886128 b :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma w545080 : v886128 (1 : v460876 g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma w963817 (hL2 : v972529) (γ δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 (v089970 δ.1 τ) = v089970 (γ * δ).1 τ := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  simp only [h1]
  rw [show ((γ * δ : w467740 g) : v460876 g ℤ) = γ.1 * δ.1 from rfl, w231131]
  exact (((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1).symm

private lemma w581330 (hL2 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  rw [h1, show ((1 : w467740 g) : v460876 g ℤ) = 1 from rfl, w545080]
  exact (h3 τ).1

private lemma w674475 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (γ⁻¹).1 (v089970 γ.1 τ) = τ := by
  rw [w963817 hL2 _ _ hτ, inv_mul_cancel, w581330 hL2]

private lemma w009097 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 (v089970 (γ⁻¹).1 τ) = τ := by
  rw [w963817 hL2 _ _ hτ, mul_inv_cancel, w581330 hL2]

theorem w757390 : w078834 := by
  intro g 𝔩 τ₀ O hN hO ⟨τ₁, w705926, w597737⟩
  have hL2 := w465531
  obtain ⟨w640917, w555791, -, hsub, -⟩ := w504161 g 𝔩 τ₀ hN
  have w208364 : ∀ γ : w467740 g, ∃ w431854 τ', w496948 w431854 τ' ∧ v089970 γ.1 '' v460018 𝔩 τ₀ = v460018 w431854 τ' ∧
      w457948 w431854 τ' = w457948 𝔩 τ₀ := by
    intro γ
    obtain ⟨h1, h2, -, -⟩ := hL2 g
    obtain ⟨hcj, -, hcon⟩ := w802910 g _ (h2 γ).1
    obtain ⟨w431854, w520905⟩ := hcj 𝔩
    obtain ⟨-, -, w220781⟩ := hcon 𝔩 w431854 w520905
    obtain ⟨w504272, -, -, w102701, w424745⟩ := w220781 τ₀ hN.1
    refine ⟨w431854, _, w504272 hN, ?_, w424745⟩
    rw [← w102701]
    exact Set.image_congr fun τ _ => h1 _ _
  have w412734 : ∀ γ : w467740 g, v460018 𝔩 τ₀ ⊆ v089970 γ.1 '' v460018 𝔩 τ₀ → v089970 γ.1 '' v460018 𝔩 τ₀ = v460018 𝔩 τ₀ := by
    intro γ hXZ
    obtain ⟨w431854, τ', hN', w512847, w424745⟩ := w208364 γ
    rw [w512847] at hXZ ⊢
    obtain ⟨-, w479020, -, -, -⟩ := w504161 g w431854 τ' hN'
    obtain ⟨w543042, w023248, w731127⟩ := w479020 τ₀ (hXZ w640917)
    rw [← w023248] at hXZ ⊢
    exact (((hsub w431854 w543042).2 hXZ).2 (by rw [w731127, w424745])).symm
  obtain ⟨O₁, K, w465270, w228987, hK, hKs, w322219⟩ := (w542662 g).2.2.2.2 τ₁ w597737.1
  have hfin : (w537560 (v460018 𝔩 τ₀) K).Finite := (w458990 g 𝔩 τ₀ hN).1 K hKs hK
  set 𝒳 : Set (Set (w300491 g)) := {Z ∈ w537560 (v460018 𝔩 τ₀) K | Z ≠ v460018 𝔩 τ₀}
  have w911477 : 𝒳.Finite := hfin.subset fun Z w512847 => w512847.1
  have w368315 : ∀ Z ∈ 𝒳, ∃ w431854 τ', w496948 w431854 τ' ∧ Z = v460018 w431854 τ' := by
    rintro Z ⟨⟨⟨γ, rfl⟩, -⟩, -⟩
    obtain ⟨w431854, τ', hN', w512847, -⟩ := w208364 γ
    exact ⟨w431854, τ', hN', w512847⟩
  obtain ⟨hN₁, w705239, -⟩ := w555791 τ₁ w597737
  have hτ₂ : ∃ τ₂ ∈ O ∩ O₁ ∩ v460018 𝔩 τ₀, τ₂ ∉ ⋃₀ 𝒳 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, -, -, hcov⟩ := w504161 g 𝔩 τ₁ hN₁
    obtain ⟨Z, w965914, hXZ⟩ := hcov (O ∩ O₁) 𝒳 (hO.inter w465270) ⟨w705926, w228987⟩ w911477 w368315
      (by rw [w705239]; exact hcon)
    rw [w705239] at hXZ
    obtain ⟨⟨⟨γ, rfl⟩, -⟩, w713276⟩ := w965914
    exact w713276 (w412734 γ hXZ)
  obtain ⟨τ₂, ⟨⟨w047159, w642700⟩, w368252⟩, w986589⟩ := hτ₂
  have hclosed : ∀ τ ∈ w499241 g, τ ∈ closure (⋃₀ 𝒳) → τ ∈ ⋃₀ 𝒳 := by
    intro τ w925897 w242877
    rw [w911477.closure_sUnion, Set.mem_iUnion₂] at w242877
    obtain ⟨Z, w512847, w486499⟩ := w242877
    obtain ⟨w431854, τ', hN', rfl⟩ := w368315 Z w512847
    exact ⟨_, w512847, (w504161 g w431854 τ' hN').2.2.1 τ w925897 w486499⟩
  refine ⟨O ∩ O₁ ∩ (closure (⋃₀ 𝒳))ᶜ, fun τ h => h.1.1,
    (hO.inter w465270).inter isClosed_closure.isOpen_compl,
    ⟨τ₂, ⟨⟨w047159, w642700⟩, fun hc => w986589 (hclosed τ₂ w368252.1 hc)⟩, w368252⟩, ?_⟩
  rintro τ ⟨⟨⟨-, w366230⟩, w242877⟩, w886642⟩ γ w278049
  have w925897 : τ ∈ w499241 g := w886642.1
  have hinv : v089970 (γ⁻¹).1 '' v460018 𝔩 τ₀ = v460018 𝔩 τ₀ := by
    by_contra w713276
    have w486499 : τ ∈ v089970 (γ⁻¹).1 '' v460018 𝔩 τ₀ := ⟨_, w278049, w674475 hL2 γ w925897⟩
    exact w242877 (subset_closure ⟨_, ⟨⟨⟨γ⁻¹, rfl⟩, τ, w486499, w322219 ⟨w366230, w925897⟩⟩, w713276⟩, w486499⟩)
  calc v089970 γ.1 '' v460018 𝔩 τ₀ = v089970 γ.1 '' (v089970 (γ⁻¹).1 '' v460018 𝔩 τ₀) := by rw [hinv]
    _ = v460018 𝔩 τ₀ := by
      rw [Set.image_image]
      exact (Set.image_congr fun x hx => w009097 hL2 γ hx.1).trans                           (Set.image_id _)

end w810138

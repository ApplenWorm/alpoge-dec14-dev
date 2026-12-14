import Mathlib
import P.M94773
import P.M63649
import P.M11101
import P.M31547
import P.M57080
import P.M71076

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem w126646 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  rw [h₁]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).1

private theorem w201717 (hL2 : v972529) (δ γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (δ * γ).1 τ = v089970 δ.1 (v089970 γ.1 τ) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  have hmul : v886128 (δ * γ).1 = v886128 δ.1 * v886128 γ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h₁, h₁, h₁, hmul]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).2.2 _ (h₂ δ).1

private theorem w674475 (hL2 : v972529) (δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 δ⁻¹.1 (v089970 δ.1 τ) = τ := by
  obtain ⟨h₁, -, h₃, -⟩ := hL2 g
  rw [← w201717 hL2 _ _ hτ, inv_mul_cancel, h₁]
  have w313712 : v886128 (1 : w467740 g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [w313712]
  exact (h₃ τ).1

private theorem w665917 (hL2 : v972529) (w828501 : w997614) {𝔩 : Lie g} {τ₀ : w300491 g} (hN : w496948 𝔩 τ₀)
    (γ : w467740 g) : ∃ w431854 : Lie g, w496948 w431854 (v089970 γ.1 τ₀) ∧ v089970 γ.1 '' v460018 𝔩 τ₀ = v460018 w431854 (v089970 γ.1 τ₀) := by
  obtain ⟨h₁, h₂, -, -⟩ := hL2 g
  have hα := (h₂ γ).1
  obtain ⟨w431854, hC⟩ := (w828501 g _ hα).1 𝔩
  have h := ((w828501 g _ hα).2.2 𝔩 w431854 hC).2.2 τ₀ hN.1
  have hact : v089970 γ.1 = w913766 (v886128 γ.1) := funext (h₁ γ.1)
  exact ⟨w431854, hact ▸ h.1 hN, hact ▸ h.2.2.2.1⟩

private theorem w518841 (hL2 : v972529) (w115471 : w526792) (hW : w194522) {𝔩 : Lie g} {τ₀ : w300491 g}
    (hN : w496948 𝔩 τ₀) (K : Set (w300491 g)) (hK : K ⊆ w499241 g) (hKc : IsCompact K) :
    (w537560 (v460018 𝔩 τ₀) K).Finite := by
  obtain ⟨c, G, hc, hG⟩ := (w115471 g).2.2.2.1 K hK hKc
  have hF := hW g c 𝔩 τ₀ hc hN
  refine (G.finite_toSet.biUnion fun δ _ => hF.image fun Z => v089970 δ⁻¹.1 '' Z).subset ?_
  rintro Z ⟨⟨γ, rfl⟩, κ, w476001, w429160⟩
  obtain ⟨δ, w037486, hδ⟩ := hG κ w429160
  have hcomp : v089970 δ.1 '' (v089970 γ.1 '' v460018 𝔩 τ₀) = v089970 (δ * γ).1 '' v460018 𝔩 τ₀ := by
    rw [Set.image_image]
    exact Set.image_congr fun τ hτ => (w201717 hL2 δ γ hτ.1).symm
  have w418967 : v089970 δ.1 '' (v089970 γ.1 '' v460018 𝔩 τ₀) ∈ w537560 (v460018 𝔩 τ₀) {τ | v354052 c τ} :=
    ⟨⟨δ * γ, hcomp⟩, v089970 δ.1 κ, Set.mem_image_of_mem _ w476001, hδ⟩
  have w266882 : v089970 δ⁻¹.1 '' (v089970 δ.1 '' (v089970 γ.1 '' v460018 𝔩 τ₀)) = v089970 γ.1 '' v460018 𝔩 τ₀ := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id (v089970 γ.1 '' v460018 𝔩 τ₀)]
    refine Set.image_congr ?_
    rintro σ ⟨τ, hτ, rfl⟩
    exact w674475 hL2 δ (w126646 hL2 γ hτ.1)
  exact Set.mem_biUnion (Finset.mem_coe.2 w037486) ⟨_, w418967, w266882⟩

theorem w458990 : w410663 := by
  have hL2 := w465531
  have w847376 := w504161
  have w828501 := w802910
  have w115471 := w542662
  have hW := w690154
  intro g 𝔩 τ₀ hN
  refine ⟨w518841 hL2 w115471 hW hN, fun Γ => ?_⟩
  have w887369 : ∀ (O K : Set (w300491 g)), IsCompact K → K ⊆ w499241 g → O ∩ w499241 g ⊆ K →
      ∃ 𝒳 : Set (Set (w300491 g)), 𝒳.Finite ∧ (∀ Z ∈ 𝒳, ∃ γ ∈ Γ, Z = v089970 γ.1 '' v460018 𝔩 τ₀) ∧
        O ∩ w059429 Γ (v460018 𝔩 τ₀) ⊆ ⋃₀ 𝒳 := by
    intro O K hKc hKs w398159
    refine ⟨{Z ∈ w537560 (v460018 𝔩 τ₀) K | ∃ γ ∈ Γ, Z = v089970 γ.1 '' v460018 𝔩 τ₀},
      (w518841 hL2 w115471 hW hN K hKs hKc).subset fun Z w512847 => w512847.1, fun Z w512847 => w512847.2, ?_⟩
    rintro σ ⟨w201214, γ, hγ, τ, hτ, rfl⟩
    have hs : v089970 γ.1 τ ∈ w499241 g := w126646 hL2 γ hτ.1
    exact ⟨v089970 γ.1 '' v460018 𝔩 τ₀, ⟨⟨⟨γ, rfl⟩, v089970 γ.1 τ, Set.mem_image_of_mem _ hτ, w398159 ⟨w201214, hs⟩⟩,
      γ, hγ, rfl⟩, Set.mem_image_of_mem _ hτ⟩
  refine ⟨fun τ hτ w005232 => ?_, fun w431854 τ' hN' hsub => ?_⟩
  · obtain ⟨O, K, hO, w993450, hKc, hKs, w398159⟩ := (w115471 g).2.2.2.2 τ hτ
    obtain ⟨𝒳, w283097, w512847, hcov⟩ := w887369 O K hKc hKs w398159
    have w754823 : τ ∈ closure (⋃₀ 𝒳) := closure_mono hcov (hO.inter_closure ⟨w993450, w005232⟩)
    rw [w283097.closure_sUnion, Set.mem_iUnion₂] at w754823
    obtain ⟨Z, w965914, w486499⟩ := w754823
    obtain ⟨γ, hγ, rfl⟩ := w512847 Z w965914
    obtain ⟨w813259, w862039, heq⟩ := w665917 hL2 w828501 hN γ
    rw [heq] at w486499
    have hmem := (w847376 g w813259 _ w862039).2.2.1 τ hτ w486499
    rw [← heq] at hmem
    obtain ⟨τ'', w813094, rfl⟩ := hmem
    exact ⟨γ, hγ, τ'', w813094, rfl⟩
  · obtain ⟨O, K, hO, w993450, hKc, hKs, w398159⟩ := (w115471 g).2.2.2.2 τ' hN'.1
    obtain ⟨𝒳, w283097, w512847, hcov⟩ := w887369 O K hKc hKs w398159
    have hws : ∀ Z ∈ 𝒳, ∃ w813259 τ'', w496948 w813259 τ'' ∧ Z = v460018 w813259 τ'' := by
      intro Z w965914
      obtain ⟨γ, -, rfl⟩ := w512847 Z w965914
      obtain ⟨w813259, w862039, heq⟩ := w665917 hL2 w828501 hN γ
      exact ⟨w813259, _, w862039, heq⟩
    obtain ⟨Z, w965914, w647740⟩ := (w847376 g w431854 τ' hN').2.2.2.2 O 𝒳 hO w993450 w283097 hws
      fun σ hσ => hcov ⟨hσ.1, hsub hσ.2⟩
    obtain ⟨γ, hγ, rfl⟩ := w512847 Z w965914
    exact ⟨γ, hγ, w647740⟩

end w810138

import Mathlib
import P.M07519
set_option autoImplicit false

namespace w810138.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {w060384 : Set A → Prop}

private theorem w136959 {W T : Set A} (hT : w060384 T) (w970608 : W ⊆ T) :
    w316019 X 𝓕 w060384 W ≤ (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  unfold w316019
  have h : sInf {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, w970608, rfl⟩
  omega

private theorem w808193
    (hmono : ∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W')
    (w464930 : ∀ W, w989219 X 𝓕 W → ∃ S, IsLeast {S | w060384 S ∧ W ⊆ S} S) {W : Set A}
    (hW : w989219 X 𝓕 W) :
    ∃ T, w060384 T ∧ W ⊆ T ∧ (∀ T', w060384 T' → W ⊆ T' → T ⊆ T') ∧
      w316019 X 𝓕 w060384 W = (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  obtain ⟨T, ⟨hT, w970608⟩, w800715⟩ := w464930 W hW
  refine ⟨T, hT, w970608, fun T' h₁ h₂ => w800715 ⟨h₁, h₂⟩, ?_⟩
  unfold w316019
  have w713276 : ({n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, w970608, rfl⟩
  obtain ⟨S, hS, w328628, hSn⟩ := Nat.sInf_mem w713276
  have h₁ : sInf {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, w970608, rfl⟩
  have h₂ : dim X 𝓕 T ≤ dim X 𝓕 S := hmono _ _ (w800715 ⟨hS, w328628⟩)
  have h₃ : sInf {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} = dim X 𝓕 T := by omega
  rw [h₃]

theorem w483806 : w966260 → v461021 := by
  intro h1 A X 𝓕 w060384 hN hS0 w714320 S V hS hV w361248
  obtain ⟨-, -, -, hmono, w401429⟩ := h1 A X 𝓕 hN
  have hlt : ∀ W W', w989219 X 𝓕 W → w989219 X 𝓕 W' → W ⊂ W' →
      dim X 𝓕 W < dim X 𝓕 W' := fun W W' hW hW' h => (w401429 W hW).2 W' hW' h
  refine ⟨{Q | w061664 X 𝓕 w060384 V Q ∧ w018698 X 𝓕 w060384 S V Q},
    (w714320 V hV).subset fun Q hQ => hQ.1, fun Q hQ => hQ.2, ?_⟩
  rintro W ⟨T, hT, -, w955476, hdim⟩
  have hW : w989219 X 𝓕 W := w955476.prop.1
  have hWV : W ⊆ V := fun x hx => (w955476.prop.2 hx).1
  have w970608 : W ⊆ T := fun x hx => (w955476.prop.2 hx).2
  have w633439 : w316019 X 𝓕 w060384 W < (dim X 𝓕 S : ℤ) - dim X 𝓕 V := by
    have := w136959 (X := X) (𝓕 := 𝓕) hT w970608
    omega
  set D : Set ℕ := {d | ∃ W', w989219 X 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    w316019 X 𝓕 w060384 W' ≤ w316019 X 𝓕 w060384 W ∧ dim X 𝓕 W' = d}
  have w564942 : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have w269598 : BddAbove D := ⟨dim X 𝓕 V, by
    rintro _ ⟨W', -, -, w315812, -, rfl⟩
    exact hmono _ _ w315812⟩
  obtain ⟨U, hU, hWU, hUV, w919999, hdU⟩ := Nat.sSup_mem w564942 w269598
  have w808703 : w061664 X 𝓕 w060384 V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' w111655 => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim X 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, w111655, hcon.trans w919999, rfl⟩
    have h₁ := le_csSup w269598 hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', w464930, w966415⟩ := w808193 hmono hS0.2 hU
  refine ⟨U, ⟨w808703, T', hT', w464930 S hS (hUV.trans w361248),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, w736002⟩ hUY
    by_contra w012778
    have hss : U ⊂ Y := ⟨hUY, w012778⟩
    have h₁ := w808703.2.2 Y hY hss (w736002.trans Set.inter_subset_left)
    have h₂ := w136959 (X := X) (𝓕 := 𝓕) hT'
      (w736002.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

end w810138.F

import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section
namespace w810138.w231670

variable {g : ℕ}

private theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B :=
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) from
    Matrix.map_mul

private theorem w893910 (hL : v972529) (δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 δ.1 τ ∈ w499241 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).1

private theorem w240270 (hL : v972529) (δ ε : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 ε.1 (v089970 δ.1 τ) = v089970 (ε * δ).1 τ := by
  rw [(hL g).1 δ.1, (hL g).1 ε.1, (hL g).1 (ε * δ).1,
    ← (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 ε).1]
  exact congrArg (fun α => w913766 α τ) (w231131 ε.1 δ.1).symm

private theorem w674475 (hL : v972529) (δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 δ⁻¹.1 (v089970 δ.1 τ) = τ := by
  rw [w240270 hL δ δ⁻¹ hτ, inv_mul_cancel, (hL g).1]
  have h1 : v886128 ((1 : w467740 g).1) = 1 :=
    show (1 : v460876 g ℤ).map (Int.castRingHom ℚ) = 1 from Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1]
  exact ((hL g).2.2.1 τ).1

private theorem w009097 (hL : v972529) (δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 δ.1 (v089970 δ⁻¹.1 τ) = τ := by
  simpa using w674475 hL δ⁻¹ hτ

private theorem w233089 (hL : v972529) (δ : w467740 g) {S : Set (w300491 g)} (hS : S ⊆ w499241 g) :
    v089970 δ.1 '' S ⊆ w499241 g := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact w893910 hL δ (hS hσ)

private theorem w025728 (hL : v972529) (δ : w467740 g) {S : Set (w300491 g)} (hS : S ⊆ w499241 g) :
    v089970 δ⁻¹.1 '' (v089970 δ.1 '' S) = S := by
  ext τ
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rwa [w674475 hL δ (hS hσ)]
  · intro hτ
    exact ⟨_, ⟨τ, hτ, rfl⟩, w674475 hL δ (hS hτ)⟩

private theorem w700870 (hL : v972529) (δ : w467740 g) {S : Set (w300491 g)} (hS : S ⊆ w499241 g) :
    v089970 δ.1 '' (v089970 δ⁻¹.1 '' S) = S := by
  simpa using w025728 hL δ⁻¹ hS

private theorem w253824 {𝓕 : Set (w300491 g → ℂ)} {W : Set (w300491 g)} (h : v556251 𝓕 W) :
    W ⊆ w499241 g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem w225900 (hL : v972529) {Γ : Subgroup (w467740 g)} {S : Set (w300491 g)} (h : w733592 Γ S) :
    S ⊆ w499241 g := by
  obtain ⟨𝔥, -, rfl⟩ := h
  rintro _ ⟨γ, -, τ, hτ, rfl⟩
  exact w893910 hL γ hτ.1

section
variable {M : ℕ} (hL : v972529)
  (hA : ∀ (γ : w467740 g) W, v556251 (w500648 M) W → v556251 (w500648 M) (v089970 γ.1 '' W))
include hL hA

private theorem w357232 (δ : w467740 g) {W : Set (w300491 g)} (hW : w989219 (w500648 M) W) :
    w989219 (w500648 M) (v089970 δ.1 '' W) := by
  obtain ⟨hc, w713276, hirr⟩ := hW
  refine ⟨hA δ W hc, w713276.image _, fun A B w539986 hBc hsub => ?_⟩
  have hWs := w253824 hc
  have hcov : W ⊆ v089970 δ⁻¹.1 '' A ∪ v089970 δ⁻¹.1 '' B := by
    intro τ hτ
    rcases hsub ⟨τ, hτ, rfl⟩ with h | h
    · exact Or.inl ⟨_, h, w674475 hL δ (hWs hτ)⟩
    · exact Or.inr ⟨_, h, w674475 hL δ (hWs hτ)⟩
  rcases hirr _ _ (hA _ _ w539986) (hA _ _ hBc) hcov with h | h
  · left
    calc v089970 δ.1 '' W ⊆ v089970 δ.1 '' (v089970 δ⁻¹.1 '' A) := Set.image_mono h
      _ = A := w700870 hL δ (w253824 w539986)
  · right
    calc v089970 δ.1 '' W ⊆ v089970 δ.1 '' (v089970 δ⁻¹.1 '' B) := Set.image_mono h
      _ = B := w700870 hL δ (w253824 hBc)

private theorem w930155 (δ : w467740 g) {W : Set (w300491 g)} (hW : W ⊆ w499241 g) :
    v043199 (w500648 M) W ⊆ v043199 (w500648 M) (v089970 δ.1 '' W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => v089970 δ.1 '' c i, fun i j hij => ?_,
    fun i => ⟨w357232 hL hA δ (hsub i).1, Set.image_mono (hsub i).2⟩⟩
  have h := hc hij
  have hs : ∀ k, c k ⊆ w499241 g := fun k => (hsub k).2.trans hW
  show v089970 δ.1 '' c i < v089970 δ.1 '' c j
  refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.ne ?_
  rw [← w025728 hL δ (hs i), heq, w025728 hL δ (hs j)]

private theorem w243752 (δ : w467740 g) {W : Set (w300491 g)} (hW : W ⊆ w499241 g) :
    dim (w500648 M) (v089970 δ.1 '' W) = dim (w500648 M) W := by
  unfold dim
  congr 1
  refine Set.Subset.antisymm ?_ (w930155 hL hA δ hW)
  calc v043199 (w500648 M) (v089970 δ.1 '' W)
      ⊆ v043199 (w500648 M) (v089970 δ⁻¹.1 '' (v089970 δ.1 '' W)) :=
        w930155 hL hA δ⁻¹ (w233089 hL δ hW)
    _ = v043199 (w500648 M) W := by rw [w025728 hL δ hW]

private theorem w541154
    (hs : ∀ S, w733592 (w006465 g M) S → ∀ γ : w467740 g, w733592 (w006465 g M) (v089970 γ.1 '' S))
    (hl : ∀ p ∈ w499241 g, IsLeast {S | w733592 (w006465 g M) S ∧ p ∈ S} (w245002 M p))
    (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    dim (w500648 M) (w245002 M (v089970 γ.1 τ)) = dim (w500648 M) (w245002 M τ) := by
  have h1 := hl τ hτ
  have h2 := hl _ (w893910 hL γ hτ)
  have heq : w245002 M (v089970 γ.1 τ) = v089970 γ.1 '' w245002 M τ := by
    refine Set.Subset.antisymm (h2.2 ⟨hs _ h1.1.1 γ, τ, h1.1.2, rfl⟩) ?_
    have hsub : w245002 M τ ⊆ v089970 γ⁻¹.1 '' w245002 M (v089970 γ.1 τ) :=
      h1.2 ⟨hs _ h2.1.1 γ⁻¹, _, h2.1.2, w674475 hL γ hτ⟩
    calc v089970 γ.1 '' w245002 M τ ⊆ v089970 γ.1 '' (v089970 γ⁻¹.1 '' w245002 M (v089970 γ.1 τ)) := Set.image_mono hsub
      _ = w245002 M (v089970 γ.1 τ) := w700870 hL γ (w225900 hL h2.1.1)
  rw [heq, w243752 hL hA γ (w225900 hL h1.1.1)]

end

end w810138.w231670

open w810138 w810138.w231670

theorem w810138.w231670.w502543 : w810138.v972529 → w810138.w997614 → w810138.v011509 → w810138.F.w975152 → w810138.w321718 → w810138.w561525 := by
  intro hL _ hA _ hT g M 𝒯 hl γ V p hV hp w513829
  obtain ⟨-, -, -, -, w005232, -⟩ := hA g M 𝒯 hl
  obtain ⟨-, hs, w217862⟩ := hT g M 𝒯 hl
  have w464930 := fun q hq => (w217862 q hq).1
  obtain ⟨W', hW', w912923, w315812, hdim, w723954⟩ := w513829
  have w109433 : W' ⊆ w499241 g := w253824 hW'.1
  have w041650 : dim (w500648 M) (v089970 γ⁻¹.1 '' W') = dim (w500648 M) W' := w243752 hL w005232 γ⁻¹ w109433
  refine ⟨v089970 γ⁻¹.1 '' W', w357232 hL w005232 γ⁻¹ hW', ⟨_, w912923, w674475 hL γ hp⟩, ?_,
    hdim.trans_eq w041650.symm, ?_⟩
  · rintro _ ⟨τ', hτ', rfl⟩
    obtain ⟨v, w573381, rfl⟩ := w315812 hτ'
    rwa [w674475 hL γ (hV w573381)]
  · rintro _ ⟨τ', hτ', rfl⟩
    have hτ := w893910 hL γ⁻¹ (w109433 hτ')
    calc dim (w500648 M) (w245002 M (v089970 γ⁻¹.1 τ')) = dim (w500648 M) (w245002 M τ') := by
          rw [← w541154 hL w005232 hs w464930 γ hτ, w009097 hL γ (w109433 hτ')]
      _ ≤ dim (w500648 M) (w245002 M (v089970 γ.1 p)) + dim (w500648 M) W' := w723954 τ' hτ'
      _ = dim (w500648 M) (w245002 M p) + dim (w500648 M) (v089970 γ⁻¹.1 '' W') := by
          rw [w541154 hL w005232 hs w464930 γ hp, w041650]

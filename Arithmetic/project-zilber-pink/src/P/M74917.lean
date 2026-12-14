import Mathlib
import P.M07519
set_option autoImplicit false

namespace w810138.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {R : A → A → Prop}

private theorem v556251.w481554 {W : Set A} (hW : v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem w081844 {W W' : Set A} (h : W ⊆ W') : w373349 R W ⊆ w373349 R W' := by
  rintro τ' ⟨τ, hτ, hR⟩
  exact ⟨τ, h hτ, hR⟩

private theorem w003027.v699857 (h : w003027 X 𝓕 R) : w003027 X 𝓕 (flip R) where
  mem τ τ' hR := (h.mem τ' τ hR).symm
  left τ hτ := by
    obtain ⟨τ', hR⟩ := h.right τ hτ
    exact ⟨τ', hR⟩
  right τ' hτ' := by
    obtain ⟨τ, hR⟩ := h.left τ' hτ'
    exact ⟨τ, hR⟩
  fwd f hf := by
    obtain ⟨f', hf', hiff⟩ := h.bwd f hf
    exact ⟨f', hf', fun τ τ' hR => (hiff τ' τ hR).symm⟩
  bwd f' hf' := by
    obtain ⟨f, hf, hiff⟩ := h.fwd f' hf'
    exact ⟨f, hf, fun τ τ' hR => (hiff τ' τ hR).symm⟩

private theorem w003027.w890503 (h : w003027 X 𝓕 R) {W : Set A} (hW : v556251 X 𝓕 W) {τ τ' : A}
    (hR : R τ τ') (hτ' : τ' ∈ w373349 R W) : τ ∈ W := by
  obtain ⟨T, hT, rfl⟩ := hW
  obtain ⟨σ, hσ, w289206⟩ := hτ'
  refine ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩
  obtain ⟨f', -, hiff⟩ := h.fwd f (hT hf)
  exact (hiff τ τ' hR).2 ((hiff σ τ' w289206).1 (hσ.2 f hf))

private theorem w003027.w584707 (h : w003027 X 𝓕 R) {W : Set A} (hW : v556251 X 𝓕 W) :
    v556251 X 𝓕 (w373349 R W) := by
  obtain ⟨T, hT, rfl⟩ := hW
  refine ⟨{f' | f' ∈ 𝓕 ∧ ∃ f ∈ T, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)}, fun f' hf' => hf'.1, ?_⟩
  ext τ'
  constructor
  · rintro ⟨τ, hτ, hR⟩
    refine ⟨(h.mem τ τ' hR).2, ?_⟩
    rintro f' ⟨-, f, hf, hiff⟩
    exact (hiff τ τ' hR).1 (hτ.2 f hf)
  · rintro ⟨hτ', w307406⟩
    obtain ⟨τ, hR⟩ := h.right τ' hτ'
    refine ⟨τ, ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩, hR⟩
    obtain ⟨f', hf', hiff⟩ := h.fwd f (hT hf)
    exact (hiff τ τ' hR).2 (w307406 f' ⟨hf', f, hf, hiff⟩)

private theorem w003027.w727280 (h : w003027 X 𝓕 R) {W : Set A} (hW : v556251 X 𝓕 W) :
    w373349 (flip R) (w373349 R W) = W := by
  ext τ
  constructor
  · rintro ⟨τ', hτ', hR⟩
    exact h.w890503 hW hR hτ'
  · intro hτ
    obtain ⟨τ', hR⟩ := h.left τ (hW.w481554 hτ)
    exact ⟨τ', ⟨τ, hτ, hR⟩, hR⟩

private theorem w003027.w114467 (h : w003027 X 𝓕 R) {W : Set A} (hW : w989219 X 𝓕 W) :
    w989219 X 𝓕 (w373349 R W) := by
  obtain ⟨w292249, ⟨τ, hτ⟩, hirr⟩ := hW
  refine ⟨h.w584707 w292249, ?_, fun Y Z hY w512847 w079372 => ?_⟩
  · obtain ⟨τ', hR⟩ := h.left τ (w292249.w481554 hτ)
    exact ⟨τ', τ, hτ, hR⟩
  have hr := h.v699857
  have hcover : W ⊆ w373349 (flip R) Y ∪ w373349 (flip R) Z := by
    intro σ hσ
    obtain ⟨σ', hR⟩ := h.left σ (w292249.w481554 hσ)
    rcases w079372 ⟨σ, hσ, hR⟩ with hY' | hZ'
    · exact Or.inl ⟨σ', hY', hR⟩
    · exact Or.inr ⟨σ', hZ', hR⟩
  rcases hirr _ _ (hr.w584707 hY) (hr.w584707 w512847) hcover with hW' | hW'
  · left
    exact (w081844 hW').trans (hr.w727280 hY).subset
  · right
    exact (w081844 hW').trans (hr.w727280 w512847).subset

private theorem w003027.w477340 (h : w003027 X 𝓕 R) (W : Set A) :
    v043199 X 𝓕 W ⊆ v043199 X 𝓕 (w373349 R W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => w373349 R (c i), fun i j hij => ?_, fun i => ⟨h.w114467 (hsub i).1,
    w081844 (hsub i).2⟩⟩
  have hlt : c i < c j := hc hij
  refine lt_of_le_of_ne (w081844 hlt.le) fun heq => hlt.ne ?_
  rw [← h.w727280 (hsub i).1.1, ← h.w727280 (hsub j).1.1]
  exact congrArg (w373349 (flip R)) heq

end w810138.F

theorem w810138.F.w855986 : w810138.F.w975152 := by
  intro A X 𝓕 R h
  refine ⟨h.v699857, fun W hW => ⟨h.w584707 hW, fun τ τ' hR => ⟨fun hτ => ⟨τ, hτ, hR⟩,
    h.w890503 hW hR⟩, h.w727280 hW, h.w114467, ?_⟩⟩
  refine le_antisymm ?_ (h.w477340 W)
  have := h.v699857.w477340 (w373349 R W)
  rwa [h.w727280 hW] at this


module

public import P.M00329
import P.M78498

@[expose] public section

open Finset Filter Topology

namespace w357961

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω] {F : v412880 P} {O : w724855} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type}
  [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

end

theorem v412880.w402295 {P Z Ω : Type} [Fintype Ω] (F : v412880 P) (O : w724855)
    (hF : F.v974137 O) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : v412880 (P ⊕ Z), G.v974137 O ∧ G.v663963 Sum.inl = F ∧
      ∀ x : w048932 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.v663963 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · obtain ⟨G, hG, h1, h2⟩ := v651840.w162646 F σ hw1
    exact ⟨G, hG O hF, h1, h2⟩
  · have h𝒞 : v651840.w727695 w fun H => H.v974137 O :=
      ⟨fun f h => h.v663963 f,
        fun F' σ' hF' => w417094.v232698.w298382 ⟨O, F', w, σ', hF', hw, hw1⟩⟩
    obtain ⟨G, hG, h1, h2⟩ := h𝒞.v006164 F σ hF
    exact ⟨G, hG O fun _ h => h, h1, h2⟩

end w357961

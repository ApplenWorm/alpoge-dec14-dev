module

public import P.M44821
public import P.M13953

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w794063 {h : v166225 L} {w809109 : ℝ} {m0 : ℕ} (hL : v602443 h w809109 m0) {ι : Type} [Fintype ι]
    (ℓ : ι → h.W.M.F × h.W.M.F) {R B o δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (w775088 : ∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B)
    (hpr : ∀ i, w225675 (w962033 (ℓ i).1) ≤ o ∧ w225675 (w962033 (ℓ i).2) ≤ o) :
    ∃ (w336998 : ι → h.W.M.F × h.W.M.F) (I₀ : Finset v642603), ∀ i,
      (w964890 I₀ (w336998 i).1 ∧ w964890 I₀ (w336998 i).2) ∧
      (h.IsRat (w336998 i).1 (w809109 * R) (B + w809109 * R * Real.log (2 * R / δ)) ∧
        h.IsRat (w336998 i).2 (w809109 * R) (B + w809109 * R * Real.log (2 * R / δ))) ∧
      (dist (w336998 i).1 (ℓ i).1 ≤ w809109 * o + δ ∧ dist (w336998 i).2 (ℓ i).2 ≤ w809109 * o + δ) ∧
      (w225675 (w962033 (w336998 i).1) ≤ δ ∧ w225675 (w962033 (w336998 i).2) ≤ δ) := by
  classical
  have hc : 0 ≤ w809109 := by linarith [hL.hundred]
  have hrec : ∀ y : h.W.M.F, h.IsRat y R B → w225675 (w962033 y) ≤ o →
      ∃ (y' : h.W.M.F) (I : Finset v642603), w964890 I y' ∧
        h.IsRat y' (w809109 * R) (B + w809109 * R * Real.log (2 * R / δ)) ∧
        dist y' y ≤ w809109 * o + δ ∧ w225675 (w962033 y') ≤ δ := by
    intro y hy ho
    obtain ⟨I, hI⟩ := Ext.w152852.w590214 hy.fin
    obtain ⟨y', J, -, w513829, hr, hd, hp, -⟩ := hL.w265918 y R B δ I ∅ hy hI hR hδ hδ1
    have hm : w809109 * w225675 (w962033 y) ≤ w809109 * o := mul_le_mul_of_nonneg_left ho hc
    exact ⟨y', I ∪ J, w513829, hr, by linarith, hp⟩
  choose f₁ I₁ h₁ using fun i => hrec (ℓ i).1 (w775088 i).1 (hpr i).1
  choose f₂ I₂ h₂ using fun i => hrec (ℓ i).2 (w775088 i).2 (hpr i).2
  refine ⟨fun i => (f₁ i, f₂ i), Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i), fun i => ?_⟩
  have s₁ : I₁ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hn⟩
  have s₂ : I₂ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hn⟩
  exact ⟨⟨(h₁ i).1.mono s₁, (h₂ i).1.mono s₂⟩, ⟨(h₁ i).2.1, (h₂ i).2.1⟩,
    ⟨(h₁ i).2.2.1, (h₂ i).2.2.1⟩, ⟨(h₁ i).2.2.2, (h₂ i).2.2.2⟩⟩

end w920300.w196431

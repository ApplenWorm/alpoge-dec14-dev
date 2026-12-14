module
public import P.M56638

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w005762 (l : List h.W.M.F) (hl : ∀ x ∈ l, x.v463997 = 0) :
    (l.foldr (· ⊞₂ ·) 0).v463997 = 0 := by
  induction l with
  | nil => exact w560912.w745794
  | cons a l ih =>
    rw [List.foldr_cons, w560912.w115079, hl a List.mem_cons_self,
      ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), add_zero]

theorem w117363 (g : w354531 v642603) (y : h.W.M.F) (c : ℝ) :
    g • y.v933416 c = (g • y).v933416 c := by
  rw [w058570.v050755, w058570.w136304, ← w058570.v050755]

theorem w909078 (p : h.W.M.F) (hp : w610132 p) (hm : p.v463997 = 0) :
    ∃ p' : h.W.M.F, w610132 p' ∧ p ⊞₂ p' = 0 ∧ ∀ y : h.W.M.F, w530770 y p + w530770 y p' = 0 := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, w610132 (h.w708684 σ p) := fun σ g => by rw [← h.w909820, hp g]
  set s : Finset (L ≃ₐ[ℚ] L) := Finset.univ.erase 1 with hs
  set p' : h.W.M.F := w381257 s (fun σ => h.w708684 σ p) with hp'
  have hinv : w610132 p' := (w070370 (X := h.W.M.F)).1.w381257 (fun σ _ => hσ σ)
  have hsum : ∀ y : h.W.M.F, ∑ σ, w530770 y (h.w708684 σ p) = 0 := by
    intro y
    have e := h.w390782 p hp y
    rw [finsum_eq_sum_of_fintype, hm, mul_zero] at e
    exact e
  have h1 : ∀ y : h.W.M.F, 0 ≤ w530770 y p + w530770 y p' := by
    intro y
    have e := hsum y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)), (h.w796744 1 1 p).2] at e
    have e2 := w667358 y s (fun σ => h.w708684 σ p)
    linarith
  set q : h.W.M.F := p ⊞₂ p' with hq
  have w761839 : ∀ y : h.W.M.F, 0 ≤ w530770 y q := fun y => (h1 y).trans (w828581 y p p')
  have w781514 : w610132 q := (w070370 (X := h.W.M.F)).1.box p hp p' hinv
  have w125084 : q.v463997 = 0 := by
    rw [hq, w560912.w115079, hm, zero_add, hp']
    apply h.w005762
    intro x hx
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hx
    rw [(h.w483994 σ p).1, hm]
  have hsq : ∑ σ, w530770 q (h.w708684 σ q) = 0 := by
    have e := h.w390782 q w781514 q
    simp only [finsum_eq_sum_of_fintype, w125084, mul_zero] at e
    exact e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ w530770 q (h.w708684 σ q) := fun σ _ => by
    rw [w044525]; exact w761839 _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsq 1 (Finset.mem_univ _)
  rw [(h.w796744 1 1 q).2, w206583] at h0
  have w190203 : q = 0 := w196176.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact ⟨p', hinv, w190203, fun y => le_antisymm (w677269 w190203 y) (h1 y)⟩

theorem v991666 (p : h.W.M.F) (hp : w610132 p) :
    ∃ p' : h.W.M.F, w610132 p' ∧ w560912.w880964 p p' ∧ ∀ y : h.W.M.F, w530770 y p + w530770 y p' = 0 := by
  have w749115 : w357961.v296260 (h.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact h.W.mass
  set m : ℝ := p.v463997 with w358442
  set c : h.W.M.F := p.w219048 with w839225
  have hp_eq : p = c.v933416 m := by
    rw [w839225, w560912.w219048, w560912.w028171, neg_add_cancel, w560912.w352774]
  have hc : w610132 c := fun g => by
    rw [w839225, w560912.w219048, h.w117363, hp g]
  obtain ⟨q', w315809, w339905, hip⟩ := h.w909078 c hc (by rw [w839225, w560912.w219048, w560912.w669734, w749115]; ring)
  refine ⟨q'.v933416 (-m), fun g => by rw [h.w117363, w315809 g], ?_, fun y => ?_⟩
  · show p ⊞₂ q'.v933416 (-m) = 0
    rw [hp_eq, w560912.w861523, w661912 c, w560912.w861523, w560912.w028171, w661912 q', w339905,
      neg_add_cancel, w560912.w352774]
  · have e1 := w560912.w744319 y c m
    rw [← hp_eq] at e1
    have e2 := w560912.w744319 y q' (-m)
    linarith [hip y]

theorem w097699 (p : h.W.M.F) (hp : w610132 p) (x y : h.W.M.F) :
    w530770 (x ⊞₂ y) p = w530770 x p + w530770 y p ∧ (x ⊞₂ p) ⊞₂ y = (x ⊞₂ y) ⊞₂ p ∧ dist (x ⊞₂ p) (y ⊞₂ p) = dist x y := by
  obtain ⟨p', -, w339905, hip⟩ := h.v991666 p hp
  have w013774 : p ⊞₂ p' = 0 := w339905
  have hx : w478944 p p' x := hip x
  have hy : w478944 p p' y := hip y
  refine ⟨?_, ?_, w478944.w933315 w013774 hx hy⟩
  · rw [w044525, w478944.w772878 w013774 hx hy, w044525 p x, w044525 p y]
  · rw [w661912 (x ⊞₂ p) y, ← w478944.v084743 w013774 hy hx, w661912 y x]

end Ext

end w883580.Field

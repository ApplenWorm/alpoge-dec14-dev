import P.M89480
import P.M84149
import P.M65272

set_option autoImplicit false
namespace w803620.w669288
open IntermediateField GT Set w852492
open w848704 (w687479)

theorem w036614 : w803620.w991236 := by
  intro _ down r k F L _ _ _ _ _ _ _ _ K _ _ j _ f fr W gt
  let _ : Algebra w687479 k := (IsAlgClosed.lift (R := ℚ) (S := w687479) (M := k)).toRingHom.toAlgebra
  obtain ⟨s, G, fs, w605166, -, w055576, w327731⟩ := w695254.v467982 f finite_empty
  obtain ⟨s', g, w961463, fg, -, tg, dg⟩ := w695254.v467982 gt.1 finite_empty
  have w951282 : adjoin F (j '' G) = ⊤ := by rw [← w971542, w055576, coe_top, image_univ, fr.1]
  choose t w785716 ht using fun w : W => w142557 (w951282.ge (mem_top (x := w.1)))
  obtain ⟨S, w427920, a, b⟩ : ∃ S : Set F, S.Finite ∧ s' ⊆ S ∧ ∀ w ∈ g, t w ⊆ S :=
    ⟨s' ∪ ⋃ w ∈ g, t w, w961463.union (fg.biUnion fun w _ => w785716 w), subset_union_left, fun w m => (subset_biUnion_of_mem (u := t) m).trans subset_union_right⟩
  obtain ⟨M, k₀, hM, f₀, h₀⟩ := w721983 (k := k) w687479 (((fs.image (algebraMap k L)).union (w427920.image (algebraMap F L))).union (w605166.image j))
  have := w684624 w687479 k₀
  obtain ⟨j', hj⟩ : ∃ j' : adjoin k₀ G →ₐ[k₀] L, ∀ a, j' a = j a := ⟨(j.restrictScalars k₀).comp (adjoin k₀ G).val, fun _ => rfl⟩
  have w601798 : j '' G ⊆ range j' := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨⟨x, subset_adjoin _ _ m⟩, hj _⟩
  have fr' : v810589 F j' := ⟨top_unique (w951282.ge.trans (adjoin.mono _ _ _ w601798)), fr.2.trans (w327731 k₀ fun x m => ⟨⟨x, (h₀ x).2 (hM (.inl (.inl ⟨x, m, rfl⟩)))⟩, rfl⟩)⟩
  have w983202 : v775441 k₀ (adjoin k₀ S) := w638958 (IsScalarTower.toAlgHom k F L) h₀ fun x m => hM (.inl (.inr ⟨x, m, rfl⟩))
  have w763547 : v775441 k₀ (adjoin k₀ G) := w638958 j h₀ fun x m => hM (.inr ⟨x, m, rfl⟩)
  obtain ⟨C, hC⟩ := w962369 down j' (w695254.w726947 w605166) fr' (adjoin k₀ S) W gt fg tg (dg _ fun x m => ⟨⟨x, subset_adjoin _ _ (a m)⟩, rfl⟩)
    (fun w m => ht w (adjoin (adjoin k₀ S) (range j')).toSubfield
      (fun c n => IntermediateField.algebraMap_mem (adjoin (adjoin k₀ S) (range j')) (⟨c, subset_adjoin _ _ (b w m n)⟩ : adjoin k₀ S)) (w601798.trans (subset_adjoin _ _)))
    fun L₀ j₀ h => r k₀ (adjoin k₀ S) L₀ (adjoin k₀ G) j₀ f₀ (w695254.w726947 w427920) w983202 (w695254.w726947 w605166) w763547 h
  refine ⟨adjoin k (Subtype.val '' (C : Set (adjoin k₀ G))), ?_⟩
  rw [w971542, image_image, hC]
  exact congrArg _ (image_congr fun x _ => hj x)
end w803620.w669288

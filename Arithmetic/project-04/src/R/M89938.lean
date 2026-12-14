import Mathlib
import R.M92452
import R.M09175
import R.M27521
import R.M98547
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace w947660

private theorem w331053 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Opens)
    (h1 : IsIso (f ∣_ (g ⁻¹ᵁ V))) (h2 : IsIso (g ∣_ V)) : IsIso ((f ≫ g) ∣_ V) := by
  have := h1
  have := h2
  have h : IsIso (f ∣_ (g ⁻¹ᵁ V) ≫ g ∣_ V) := inferInstance
  rw [morphismRestrict_comp]
  exact h

private theorem w842359 {X : Scheme.{u}} (s : w129261 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.w602982 S)
    (i : ℕ) (hi : i ≤ s.length) :
    IsIso (s.w011900 i ∣_ U) := by
  revert hi
  induction i with
  | zero =>
    intro _
    show IsIso (s.w011900 0 ∣_ U)
    have h0 : (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0).op = 𝟙 (op (0 : ℕ)) := rfl
    have : IsIso (s.w011900 0) := by
      rw [w129261.w521459, w129261.w699918, h0, CategoryTheory.Functor.map_id,
        Category.id_comp]
      infer_instance
    infer_instance
  | succ i ih =>
    intro hi
    have hi' : i < s.length := hi
    have h2 : IsIso (s.w011900 i ∣_ U) := ih (Nat.le_of_succ_le hi)
    have hcomp : s.w058096 i ≫ s.w011900 i = s.w011900 (i + 1) :=
      s.w258410 (Nat.le_succ i)
    have hb : w718279 (s.w058096 i) (s.center i) := s.w836267 i hi'
    have hres := hb.v243971 (s.w011900 i ⁻¹ᵁ U)
    have htop : (s.center i).comap (s.w011900 i ⁻¹ᵁ U).ι = ⊤ := by
      apply w764008
      intro x hx
      have h1 := hs i hi' ((s.w011900 i ⁻¹ᵁ U).ι.base x) hx
      have hxV : (s.w011900 i ⁻¹ᵁ U).ι.base x
          ∈ ((s.w011900 i ⁻¹ᵁ U : (s.v482225 i).Opens) : Set (s.v482225 i)) := by
        rw [← Scheme.Opens.range_ι]
        exact Set.mem_range_self x
      have h2' : (s.w011900 i).base ((s.w011900 i ⁻¹ᵁ U).ι.base x) ∈ (U : Set X) := hxV
      exact Set.disjoint_left.mp hU h2' h1
    rw [htop] at hres
    have h1 : IsIso (s.w058096 i ∣_ (s.w011900 i ⁻¹ᵁ U)) := hres.w468931
    have key : IsIso ((s.w058096 i ≫ s.w011900 i) ∣_ U) :=
      w331053 (s.w058096 i) (s.w011900 i) U h1 h2
    rw [hcomp] at key
    exact key

theorem w512080 {X : Scheme.{u}} (s : w129261 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.w602982 S) :
    IsIso (s.v387898 ∣_ U) := by
  rw [w129261.w440137]
  exact w842359 s S U hU hs s.length le_rfl

theorem w615648 {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFinitePresentation f] (s : w129261 X)
    (hs : s.w602982 ((w541461 f : TopologicalSpace.Closeds X) : Set X)) :
    IsIso (s.v387898 ∣_ f.smoothLocus) := by
  refine w512080 s _ f.smoothLocus ?_ hs
  show Disjoint (f.smoothLocus : Set X) ((f.smoothLocus : Set X)ᶜ)
  exact disjoint_compl_right

end w947660

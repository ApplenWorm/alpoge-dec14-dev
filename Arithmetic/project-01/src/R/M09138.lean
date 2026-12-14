import Mathlib
import R.M27865
import R.M57058
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace w947660

namespace w541013

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : w129261 X}

private theorem w252935 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (z : ↥A) :
    (a ≫ b).base z = b.base (a.base z) := by
  simp

private theorem w683736 {A B : Scheme.{u}} (e : A ≅ B) (z : ↥B) :
    e.hom.base (e.inv.base z) = z := by
  rw [← w252935, e.inv_hom_id]
  simp

private theorem w987728 {Z W : Scheme.{u}} (g : Z ⟶ W) (I : W.IdealSheafData)
    (z : ↥Z) (hz : g.base z ∈ I.support) : z ∈ (I.comap g).support := by
  rw [Scheme.IdealSheafData.support_comap]
  exact hz

theorem w619711 (d : w541013 k f s) :
    s.w602982 ((w541461 f : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  intro i hi x hx
  obtain ⟨i₀, u, hu⟩ : ∃ (i₀ : d.cover.I₀) (u : ↥(d.cover.X i₀)),
      (d.cover.f i₀).base u = (s.w011900 i).base x := by
    obtain ⟨u, hu⟩ := d.cover.covers ((s.w011900 i).base x)
    exact ⟨d.cover.idx ((s.w011900 i).base x), u, hu⟩
  obtain ⟨w, hw1, w503105⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
  have w121965 : (pullback.fst (d.cover.f i₀) (s.w011900 i)).base w = u := hw1
  have w238543 : (pullback.snd (d.cover.f i₀) (s.w011900 i)).base w = x := w503105
  have hws : w ∈ ((s.center i).comap (pullback.snd (d.cover.f i₀) (s.w011900 i))).support := by
    refine w987728 _ _ _ ?_
    rw [w238543]
    exact hx
  obtain ⟨l, hl, hr⟩ := (d.w478302 i₀ i hi).2 ⟨w, hws⟩
  subst hr
  have ht : ((d.w491791 i₀ l hl.le).inv.base w) ∈ ((d.seq i₀).center l).support := by
    rw [d.w769526 i₀ l hl]
    refine w987728 _ _ _ ?_
    rw [w252935, w683736, w238543]
    exact hx
  have key : ((d.seq i₀).w011900 l).base ((d.w491791 i₀ l hl.le).inv.base w)
      = (pullback.fst (d.cover.f i₀) (s.w011900 (d.v182645 i₀ l))).base w := by
    rw [← d.w485872 i₀ l hl.le, w252935, w683736]
  have hres := d.w246929 i₀
  unfold w947660.w001512 at hres
  obtain ⟨-, -, -, -, hC, -⟩ := hres
  have w039145 : ((d.seq i₀).w011900 l).base ((d.w491791 i₀ l hl.le).inv.base w) ∈
      ((w541461 (d.cover.f i₀ ≫ f) : TopologicalSpace.Closeds ↥(d.cover.X i₀)) :
        Set ↥(d.cover.X i₀)) := hC l hl _ ht
  rw [← d.w523433 i₀] at w039145
  have hfin : (d.cover.f i₀).base
      (((d.seq i₀).w011900 l).base ((d.w491791 i₀ l hl.le).inv.base w)) ∈
      ((w541461 f : TopologicalSpace.Closeds ↥X) : Set ↥X) := w039145
  show (s.w011900 (d.v182645 i₀ l)).base x ∈
    ((w541461 f : TopologicalSpace.Closeds ↥X) : Set ↥X)
  rw [← hu, ← w121965, ← key]
  exact hfin

end w541013

end w947660

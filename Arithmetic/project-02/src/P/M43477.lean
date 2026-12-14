import P.M91906
import P.M82129

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580

namespace w439130.w772194.v795747

namespace w880544

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w041328 {Y : v827334 k K} {X X' : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X} (g : X' ⟶ X) [IsIso g]
    (h : w720823 Y f η) : w720823 Y (g ≫ f) (η ≫ inv g) := by
  obtain ⟨ι, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

theorem w128695 {X : Scheme.{0}} (t : w947660.w129261 X) :
    IsIso (t.w011900 0) := by
  have hd : t.v105279 (Nat.zero_le 0) = 𝟙 _ := by
    rw [w947660.w129261.v105279, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
      Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rw [w947660.w129261.w011900, hd]
  infer_instance

theorem w247468 (w743664 : w372573) {Y : v827334 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    (t : w947660.w129261 X) (hY : w720823 Y f η) (htop : Nonempty t.top) :
    ∀ i, i ≤ t.length → ∃ (Y' : v827334 k K) (η' : Spec (CommRingCat.of K) ⟶ t.v482225 i),
      w720823 Y' (t.w011900 i ≫ f) η' ∧ η' ≫ t.w011900 i = η ∧
        ∀ b', ∃ b, Y.w667821 b ≤ Y'.w667821 b' := by
  intro i
  induction i with
  | zero =>
    intro _
    have := w128695 t
    exact ⟨Y, η ≫ inv (t.w011900 0), w041328 _ hY, by simp,
      fun b' => ⟨b', le_rfl⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨w428320, w623856, w413901, w889951, hle⟩ := ih (Nat.le_of_succ_le hi)
    have w713276 : Nonempty (t.v482225 (i + 1)) := ⟨(t.v105279 hi).base htop.some⟩
    obtain ⟨Y', η', hY', w018422, hle'⟩ := w169330 w743664 w428320 (t.w011900 i ≫ f) w623856
      (t.w058096 i) (t.center i) w413901 (t.w422292 i hi) w713276
    have hs : t.w058096 i ≫ t.w011900 i = t.w011900 (i + 1) :=
      t.w258410 (Nat.le_succ i)
    refine ⟨Y', η', ?_, ?_, fun b' => ?_⟩
    · rw [← hs, Category.assoc]
      exact hY'
    · rw [← hs, ← Category.assoc, w018422, w889951]
    · obtain ⟨b, hb⟩ := hle' b'
      obtain ⟨b₀, hb₀⟩ := hle b
      exact ⟨b₀, hb₀.trans hb⟩

end w880544

theorem w021059 : w579442 := by
  intro w743664 k K _ _ _ Y X f η t hY htop
  exact w880544.w247468 w743664 t hY htop t.length le_rfl

end w439130.w772194.v795747

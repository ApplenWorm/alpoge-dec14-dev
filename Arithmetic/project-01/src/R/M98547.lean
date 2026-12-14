import Mathlib
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace w947660.w129261

variable {X : Scheme.{u}}

theorem w699918 (s : w129261 X) {i i' : ℕ} (h : i ≤ i') :
    s.v105279 h = s.w719260.map (homOfLE h).op := rfl

theorem w579160 (s : w129261 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    s.v105279 hjl ≫ s.v105279 hij = s.v105279 (hij.trans hjl) :=
  (s.w719260.map_comp (homOfLE hjl).op (homOfLE hij).op).symm

theorem w711817 (s : w129261 X) {i : ℕ} (h : i ≤ i) : s.v105279 h = 𝟙 (s.v482225 i) := by
  rw [w699918, show (homOfLE h).op = 𝟙 (op i) from rfl, s.w719260.map_id]

theorem w576399 (s : w129261 X) (i : ℕ) :
    s.w058096 i = s.v105279 (Nat.le_succ i) := rfl

theorem w836267 (s : w129261 X) (i : ℕ) (h : i < s.length) :
    w718279 (s.w058096 i) (s.center i) := s.w422292 i h

theorem w521459 (s : w129261 X) (i : ℕ) :
    s.w011900 i = s.v105279 (Nat.zero_le i) ≫ s.isoZero.hom := rfl

theorem w019596 (s : w129261 X) : s.w011900 0 = s.isoZero.hom := by
  rw [w521459, s.w711817, Category.id_comp]

theorem w877406 (s : w129261 X) (i : ℕ) :
    s.w011900 (i + 1) = s.w058096 i ≫ s.w011900 i := by
  rw [w576399]
  exact (s.w258410 (Nat.le_succ i)).symm

theorem w440137 (s : w129261 X) : s.v387898 = s.w011900 s.length := rfl

theorem v705613 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.v890150 φ h ≫ pullback.fst φ (s.w011900 i) = pullback.fst φ (s.w011900 i') :=
  Eq.trans (pullback.lift_fst _ _ _) (Category.comp_id _)

theorem v605790 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.v890150 φ h ≫ pullback.snd φ (s.w011900 i)
      = pullback.snd φ (s.w011900 i') ≫ s.v105279 h :=
  pullback.lift_snd _ _ _

end w947660.w129261

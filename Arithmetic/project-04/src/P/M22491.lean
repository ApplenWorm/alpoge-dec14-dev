module
public import P.M98314

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem w497469 (f : Frame W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) : (f.S s a).det ≠ 0 := by
  intro h
  have hs := f.det s a
  rw [h, ZMod.val_zero, pow_zero, ← map_one s] at hs
  have hζ : f.ζ = 1 := s.injective hs
  have hp := f.root.eq_orderOf
  rw [hζ, orderOf_one] at hp
  exact (Fact.out : p.Prime).ne_one hp

theorem w050953 (f : Frame W p L) (s : L ≃ₐ[ℚ] L) (a a' : F →+* L) :
    (f.S s a).det = (f.S s a').det := by
  have h := (f.det s a).symm.trans (f.det s a')
  exact ZMod.val_injective p (f.root.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

end w387988.v622112

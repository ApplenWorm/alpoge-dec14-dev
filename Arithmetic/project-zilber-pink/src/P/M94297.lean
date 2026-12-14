import Mathlib
import P.M98769

namespace v648205

namespace w507089

namespace w413431

variable {A : Type*} [AddCommGroup A]

theorem w710513 (n : ℕ) (hn : 0 < n) :
    w878995 (1 : AddMonoid.End ℤ) n ∧ w020314 (1 : AddMonoid.End ℤ) n = n := by
  have w441061 : (1 - (1 : AddMonoid.End ℤ)).ker = ⊤ := by
    rw [sub_self]
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact AddMonoidHom.mem_ker.mpr rfl
  have hN : ∀ x : ℤ, w917488 (1 : AddMonoid.End ℤ) n x = (n : ℤ) * x := by
    intro x
    simp [w917488, Finset.sum_apply]
  have hrange : (w917488 (1 : AddMonoid.End ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext x
    simp only [AddMonoidHom.mem_range, hN, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
  have w322876 : (w917488 (1 : AddMonoid.End ℤ) n).ker = ⊥ := by
    ext x
    rw [AddSubgroup.mem_bot]
    show w917488 (1 : AddMonoid.End ℤ) n x = 0 ↔ x = 0
    rw [hN]
    have : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
    intro h
    omega
  have c0 : Nat.card (v019152 (1 : AddMonoid.End ℤ) n) = n := by
    show AddSubgroup.relIndex _ _ = n
    rw [w441061, AddSubgroup.relIndex_top_right, hrange, Int.index_zmultiples, Int.natAbs_natCast]
  have c1 : Nat.card (w881043 (1 : AddMonoid.End ℤ) n) = 1 := by
    show AddSubgroup.relIndex _ _ = 1
    rw [w322876, AddSubgroup.relIndex_bot_right]
  refine ⟨⟨Nat.finite_of_card_ne_zero (by rw [c0]; omega),
    Nat.finite_of_card_ne_zero (by rw [c1]; omega)⟩, ?_⟩
  unfold w020314
  rw [c0, c1]
  simp

end w413431

end w507089

end v648205

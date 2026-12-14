import P.M42243

noncomputable section
namespace w439130.v861911.v633830
open NumberField Height w313156

namespace w754223

def w671211 (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = true} ≃ κ where
  toFun l := l.1.getLeft l.2
  invFun k := ⟨.inl k, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv k := rfl

def w189829 (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = false} ≃ τ where
  toFun l := l.1.getRight (by simpa using l.2)
  invFun t := ⟨.inr t, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv t := rfl

end w754223

open w754223 in
theorem w480039 : w754223 := by
  intro κ τ F _ _ _ _ c z Λ
  refine ⟨?_, ?_, ?_⟩
  · rw [w485692, ← logHeight_comp_equiv (w671211 κ τ) c]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => rfl
    | inr t => simp at h
  · rw [w485692, ← logHeight_comp_equiv (w189829 κ τ) z]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => simp at h
    | inr t => rfl
  · unfold w439130.v861911.w743146
    refine finsum_congr fun w => ?_
    congr 1
    apply propext
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, l', hl', hw⟩
      cases l' with
      | inl k => simp at hl'
      | inr t' => exact ⟨t, ht, t', rfl, hw⟩
    · rintro ⟨t, ht, t', -, hw⟩
      exact ⟨.inr t, ⟨t, ht, rfl⟩, .inr t', rfl, hw⟩

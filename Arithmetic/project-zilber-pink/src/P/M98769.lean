import Mathlib

namespace v648205

namespace w507089

namespace w413431

noncomputable section

variable {A : Type*} [AddCommGroup A]

def w917488 (σ : AddMonoid.End A) (n : ℕ) : AddMonoid.End A := ∑ i ∈ Finset.range n, σ ^ i

def v019152 (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (1 - σ).ker ⧸ (w917488 σ n).range.addSubgroupOf (1 - σ).ker

def w881043 (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (w917488 σ n).ker ⧸ (1 - σ).range.addSubgroupOf (w917488 σ n).ker

def w020314 (σ : AddMonoid.End A) (n : ℕ) : ℚ := (Nat.card (v019152 σ n) : ℚ) / Nat.card (w881043 σ n)

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (v019152 σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (w881043 σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

def w547387 {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    AddMonoid.End (Fin d → B) where
  toFun f i := if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩)
  map_zero' := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
  map_add' f g := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]

def w272462 {G : Type*} [CommGroup G] (φ : G →* G) : AddMonoid.End (Additive G) :=
  MonoidHom.toAdditive φ

def w878995 (σ : AddMonoid.End A) (n : ℕ) : Prop := Finite (v019152 σ n) ∧ Finite (w881043 σ n)

end

end w413431

end w507089

end v648205

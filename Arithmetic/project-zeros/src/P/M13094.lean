module

public import P.M63279
public import P.M80661
public import P.M81169
public import P.M89781

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w032252

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v468098.v717220

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem w617338 {m n : ℕ} [NeZero n] (h : m = n) (a : ZMod n) : (((a.val : ZMod m)).val : ZMod n) = a := by
  subst h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem w482246 (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (i : σ₁) (l : Fin N) :
    w920300.w686745 N (w014484 σ₁ σ₀) q (w313276 q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [w920300.w686745, w014484]

omit [DecidableEq σ₁] [DecidableEq σ₀] in
theorem w067280 (i : σ₁) : (Sum.inl i : σ₁ ⊕ σ₀) ∉ w014484 σ₁ σ₀ := by
  simp [w014484]

def w030951 (N : ℕ) : σ₁ × Fin N ≃ {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ w014484 σ₁ σ₀} :=
  Equiv.ofBijective (fun k => ⟨(Sum.inl k.1, k.2), w067280 k.1⟩)
    ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
      exact Prod.ext h'.1 h'.2,
    fun k => by
      obtain ⟨⟨a, l⟩, h⟩ := k
      cases a with
      | inl i => exact ⟨(i, l), rfl⟩
      | inr j => exact absurd h (by simp [w014484])⟩

end w920300.v468098.w032252

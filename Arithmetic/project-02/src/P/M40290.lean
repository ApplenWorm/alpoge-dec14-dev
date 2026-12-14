import P.M09808
import P.M50120

noncomputable section

namespace w439130.w902588.Pair

open Module

namespace w255707

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w391472 (hL : w325526) (A B : v211053 k F) : w169090 k A * w169090 k B ≤ w169090 k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf g hg
  rw [hL.w335429 k F] at hf hg ⊢
  intro P
  have h := P.w058150 hL.w633397 (hf P) (hg P)
  exact P.w826404 (by simp only [Finsupp.add_apply]; omega) h

omit [w030724 k F] in
theorem w230094 (M : Submodule k F) (n : ℕ) : M ^ n = @NPow.npow (Submodule k F) Monoid.toNPow n M := by
  induction n with
  | zero => rw [Submodule.pow_zero]; exact (pow_zero M).symm
  | succ n ih => rw [Submodule.pow_succ, ih]; exact (pow_succ M n).symm

theorem w535670 (hL : w325526) (A : v211053 k F) (n : ℕ) :
    @NPow.npow (Submodule k F) Monoid.toNPow n (w169090 k A) ≤ w169090 k (n • A) := by
  rw [← w230094]
  induction n with
  | zero =>
    rw [Submodule.pow_zero, zero_smul, Submodule.one_le]
    simpa using w990532 (k := k) (F := F) hL.w335429 hL.w041664 1
  | succ n ih =>
    rw [Submodule.pow_succ, succ_nsmul]
    exact (mul_le_mul' ih le_rfl).trans (w391472 hL _ _)

theorem w225882 (hL : w325526) (X : Frame k F) (U U₁ : Submodule k F) (hU : U ≤ X.R 2 0)
    (h₁ : U₁ ≤ U) : Module.Finite k (U₁ ^ 95 * U ^ 5 : Submodule k F) := by
  have hA : U ≤ w169090 k ((2 : ℤ) • X.K + 0) := hU
  have hle : U₁ ^ 95 * U ^ 5 ≤ w169090 k (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0)) :=
    (mul_le_mul' ((pow_le_pow_left' (h₁.trans hA) 95).trans (w535670 hL _ 95))
      ((pow_le_pow_left' hA 5).trans (w535670 hL _ 5))).trans (w391472 hL _ _)
  have := hL.w581873 k F (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0))
  exact Submodule.finiteDimensional_of_le hle

end w255707

open w255707 in
theorem w306848 : w800096 := by
  intro hL w252588 w780650 w325102 k F _ _ _ _ X U U₁ c E hU h₁ hdim hg w559697 h2 hlo hhi
  obtain ⟨s, hs, s', hs', Γ, hs0, w782775, hcard, hΓ⟩ := w252588 k F U₁ E X.K w559697 h2
  obtain ⟨W, w623079, w833597, w614280, w529228⟩ := w780650 k F X U c Γ hU hdim hg (by omega)
    fun P hP => (hΓ P hP).1
  have hT := w325102 k F s s' Γ W 95 hs0 w782775 (fun P hP => (hΓ P hP).2) w833597 w529228
  have w477261 : Submodule.span k {s, s'} ≤ U₁ := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hs
    · exact hs'
  have hle : (Submodule.span k {s, s'} ^ 95 * W : Submodule k F) ≤ U₁ ^ 95 * U ^ 5 :=
    mul_le_mul' (pow_le_pow_left' w477261 95) w623079
  have := w225882 hL X U U₁ hU h₁
  have e := w230094 (Submodule.span k {s, s'}) 95
  replace hT := e ▸ hT
  have key : (95 + 1) * finrank k W ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) :=
    le_trans hT (Submodule.finrank_mono hle)
  generalize finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) = b at key ⊢
  generalize finrank k W = a at key w614280
  omega

end w439130.w902588.Pair

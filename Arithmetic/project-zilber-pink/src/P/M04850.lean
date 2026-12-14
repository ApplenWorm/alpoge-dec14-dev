module
public import P.M62837
public import P.M93467
public import P.M60134

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w670120
open w569962
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w318065 (hk : 1 ≤ k) (E : h.w555175 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.w081161 E s W) (n : ℤ) :
    w322504.w553964 ((w868010 E s n (2 * ∑ v, s v + 1)).w530411
        (w904492.w264436 fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))) ≤
      ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * w322504.w553964 (W (n - 3)) := by
  have w424931 : ∀ p : (Σ v, Fin (s v)),
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [w322504.w008455, w904492.w918782]
  have h1 := w667590.w802991 E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), w322504.w553964 ((E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) ≤
      ∑ _p : (Σ v, Fin (s v)), w322504.w553964 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => w322504.w168669 (w424931 p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), w322504.w553964 (W (n - 3)) = (∑ v, s v : ℕ) * w322504.w553964 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

end w670120
end w883580.Field

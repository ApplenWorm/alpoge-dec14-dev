import P.M89898

noncomputable section

namespace w439130.w893729

open Module w902588 NumberField w848704 v010040
open scoped Classical

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (N : ℕ)

def w405182 (Q : w877358 k K) : Prop := Q.v494659 0 X.x ∧ ∃ (i j : Fin s) (l : ℕ), l ≤ N ∧ Q.val X.x = b i + l * (b j - b i)

def w860467 (w : ℕ) (f : Fin r → K) : ℝ := ⨆ Q : {Q : Fin r → w877358 k K // ∀ j, w405182 X b N (Q j)}, w881399 v X b w f Q.1

end

def w303889 {K : Type} [Field K] [Algebra w687479 K] (X : Frame w687479 K) {s : ℕ} (b : Fin s → w687479) (g N : ℕ) (V : ℝ) :
    Prop := ∃ (f : Fin g → K) (Z : Finset w687479), LinearIndependent w687479 f ∧ Submodule.span w687479 (.range f) = X.R 1 0 ∧
  w066914 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, w231743 E a) →
    finrank ℚ E * V ≤ T.v333875 fun v => -Real.log (w860467 v X b N 1 f)

def w679644 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K] (C : w209440 F K n), w236986 w687479 K = g →
    ∃ (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      v721114 C g n₀ n₁ N₀ X b e A₀ ∧ w303889 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → w687479), w678714 p b u → ∀ ε > 0,
        w076759 g n₀ n₁ N₀ m X b e u ε (V + ε * (C.H + 1) + A m s n' p ε)

def w994404 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K]
    (C : w209440 F K n), finrank ℚ F ≤ d → w236986 w687479 K = g → ∃ (Y : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (V : ℝ),
      w566199 C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ w303889 Y b g ((N₀ + 1) ^ 2) V ∧ w066914 fun E _ _ _ =>
        ∀ (X : Frame w687479 K) (R : FinitePlace F →₀ ℕ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          w231743 F ≤ w231743 E → C.v542217 F X.x → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, w163250 C X g l ν ∧ 3 * ν ≤ R l) →
          LinearIndependent w687479 f → Submodule.span w687479 (.range f) = X.R m 0 → v468383 C X m f γ γ' →
            w907786 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * v558972 l) + (2 * g - 2 + ε) * v341924 F) / finrank ℚ F + ε * C.H) + A)

end w439130.w893729

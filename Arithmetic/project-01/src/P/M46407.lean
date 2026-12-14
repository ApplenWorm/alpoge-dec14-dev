import P.M06702

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w250124 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (s : A.F) (j : ℕ), 2 ≤ k → E.w932892 (s, 1) →
    E.w915440 (j + 1) ≤ (w904492.w264436 fun i : Fin (j + 1) =>
      (E.v892529 (s, 1)).step ((E.w492462 : ℝ) - j - (i : ℕ) * k)).map (w904492.w741098 !![1, -s; 0, 1] (j + 1))

def w539729 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (ℓ : Nat.Primes) (s u : A.v129527) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
    E.w932892 (0, 1) → E.w932892 ((s : A.F), 1) →
    (A.v132842 ℓ).T.rel (A.B.w199037 ℓ ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j)))
      (A.B.w199037 ℓ ((E.v892529 ((s : A.F), 1)).step ((E.w492462 : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.v132842 ℓ).T.o) ≤
      A.B.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1))

end w439130.w906888.v602443.w237942

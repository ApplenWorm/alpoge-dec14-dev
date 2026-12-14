import P.M44278

noncomputable section

namespace w439130.w893729.w052580

open Module NumberField IsDedekindDomain w285463

def w749546 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
  w117800 g d ε (A (g, d, n))

def w847361 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : w285463 F), 2 ≤ g → finrank ℚ F ≤ d → C.w236986 = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, v885041 C l ≠ 0 → w848343 C l m) → {l | v885041 C l ≠ 0}.Finite ∧
    ∑ᶠ (l) (_ : v885041 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1) ∧
    ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), Irreducible G ∧ w486150 (8 * g - 8) z G ∧
      w338772 G ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end w439130.w893729.w052580

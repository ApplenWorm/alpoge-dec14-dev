import P.M01950

set_option autoImplicit false
noncomputable section
namespace w399838.Z
open w581521 w581521.Z w581521.H Matrix MvPolynomial
open w810138.w250134 (w418758 Indep)
open w228282.w642562 (w909225)
open Module (finrank)
open Height (logHeight logHeight₁)
def w646023 : Prop := ∀ (k : w870640) [NumberField k] (s R a m : ℕ) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (w : Fin s → k) (y : ν → k) (d : Fin s → ν → k) (Q : ν → MvPolynomial (Option (Fin s)) ℤ) (X : ∀ b, κ b → k) (e : β → ℤ),
  w524132 R → s + Fintype.card ν + a + m ≤ R →
  (∀ q, w418758 (Q q) R (2 ^ R) ∧ aeval (fun o : Option _ => o.elim (y q) w) (Q q) = 0 ∧
    aeval (fun o : Option _ => o.elim (y q) w) (pderiv none (Q q)) ≠ 0 ∧
    ∀ c, d c q * aeval (fun o : Option _ => o.elim (y q) w) (pderiv none (Q q)) +
      aeval (fun o : Option _ => o.elim (y q) w) (pderiv (some c) (Q q)) = 0) →
  Indep w (A 4 R) → (∀ b, X b ≠ 0) →
  (∀ (v : AbsoluteValue k ℝ) (t : ℝ), 0 ≤ t → (∀ p q, v (p + q) ≤ Real.exp t * max (v p) (v q)) → ∃ I : Fin s → ν,
    (of fun i j => d i (I j)).det ≠ 0 ∧ ∑ b, e b * Real.log (⨆ i, v (X b i)) ≤
      a * (Real.log (v (of fun i j => d i (I j)).det) - ∑ j, 2 * Real.posLog (v (y (I j)))) + m * t) →
  ∑ b, e b * logHeight (X b) ≤ ∑ c, logHeight₁ (w c) + A 4 R * finrank ℚ k * (w909225 k + finrank ℚ k)
def w120858 : Prop := w056784.H.w776904 (w299695.w731930 20) → w636366 → w646023
end w399838.Z

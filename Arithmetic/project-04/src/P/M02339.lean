import P.M94074

noncomputable section

open NumberField Height Module Polynomial

namespace w439130.w705092

def w079098 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ)
  (D : Basis (Fin n) K (Derivation k K K)) (y : Fin (d + 2) → K), Function.Injective y → y 0 = 0 → y 1 = 1 →
  FiniteDimensional (IntermediateField.adjoin k (Set.range y)) K → ∀ j : ℕ, ∃ f : K, f ≠ 0 ∧
    ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
      ((∀ a b, a ≠ b → O.valuation (y a - y b) = 1) → ∀ i, O.valuation (u i) = 1) ∧
        ∀ a, O.valuation (y a ^ j * f) ≤ O.valuation (w927390 D u) ^ (j + n + 3)

variable (d m r : ℕ) (ε B : ℝ)

def w714344 : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ y : Fin d → F, Function.Injective y →
    w266979 y ≤ (1 + ε) * (w563039 (w079489 y) + Real.log |(NumberField.discr F : ℝ)|) + B

def w447128 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E), Function.Injective α →
    f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      w266979 α / finrank F E ≤ (1 + ε) * (w563039 {w | ¬ w966096 f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def w942343 : Prop := ∀ y : Fin d → ℤ, Function.Injective y →
  (Finset.univ.gcd fun p : Fin d × Fin d => y p.1 - y p.2) = 1 →
    ∀ a b, |(y a - y b : ℝ)| ≤ B * w570589 (∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j)) ^ (1 + ε)

def w928100 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * w786390 f * w570589 (f.leadingCoeff * f.discr) ^ ε ∧
    |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * w570589 f.leadingCoeff * min |(f.discr : ℝ)| (w570589 f.discr * √|(f.discr : ℝ)|) *
      w570589 (f.leadingCoeff * f.discr) ^ ε

def w785182 : Prop := ∀ f : ℤ[X], f.Monic → f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * w786390 f ^ (1 + ε)

def w425401 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ∀ q : ℚ, aeval q f ≠ 0 → ‖α - q‖ ≤ ‖α - β‖ →
    B / (w786390 f * (q.den : ℝ) ^ 2 * (size f * q.den) ^ ε) ≤ ‖α - q‖

def w385284 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ x y V : ℤ, IsCoprime x y → V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 →
    max |(x : ℝ)| |(y : ℝ)| ^ (d - 2) ≤
      B * w570589 V * min (w570589 f.discr) √|(f.discr : ℝ)| * size f ^ (d - 2) * w570589 (V * f.discr) ^ ε

def w571842 : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x y : ℤ) (H : ℝ), IsCoprime x y → MvPolynomial.eval ![x, y] G ≠ 0 → H = max |(x : ℝ)| |(y : ℝ)| →
    H ^ (d - 2) ≤ B * w570589 (MvPolynomial.eval ![x, y] G) * L ^ (2 * d - 3) * (H * L) ^ ε

def w477382 : Prop := ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E),
    Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      (w266979 α - w161648 α / m) / finrank F E ≤
        (1 + ε) * (w563039 {w | ¬ w354212 m f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def w960420 : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ),
  G.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x z y : ℤ) (H : ℝ), IsCoprime x z → y ≠ 0 → y ^ m = MvPolynomial.eval ![x, z] G → H = max |(x : ℝ)| |(z : ℝ)| →
    H ^ (d - 2 - d / m : ℝ) ≤ B * L ^ (2 * d - 3 + 1 / m : ℝ) * (H * L) ^ ε

def w443868 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : Fin d → F), Function.Injective y →
  w266979 y / finrank ℚ F ≤ (1 + ε) * (w563039 (w079489 y) / finrank ℚ F) +
    B * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ B)

def w673823 : Prop := w714344 d r ε B ∧ w447128 d r ε B ∧ w942343 d ε B ∧ w928100 d ε B ∧
  w785182 d ε B ∧ w425401 d ε B⁻¹ ∧ (∀ m, m ∣ d → d < m * (d - 2) → w477382 d m r ε B) ∧
    (3 ≤ d → w385284 d ε B ∧ w571842 d ε B ∧ ∀ m, 0 < m → w960420 d m ε B)

def v531393 : Prop := ∀ g d : ℕ, d ≤ g → w673823 d g (1 / (g + 1)) (ack 16 (g + 5))

def w041569 : Prop := ∀ g d : ℕ, d ≤ g → w443868 d (1 / (g + 1)) (ack 16 (g + 5))

theorem w340495 : (v819083 ↔ ∀ d r, ∀ ε > 0, ∃ B, w714344 d r ε B) ∧
    (v501818 ↔ ∀ d r, ∀ ε > 0, ∃ B, w447128 d r ε B) ∧ (v244741 ↔ ∀ d, ∀ ε > 0, ∃ B, w942343 d ε B) ∧
    (w940242 ↔ ∀ d, ∀ ε > 0, ∃ B, w928100 d ε B) ∧ (w626297 ↔ ∀ d, ∀ ε > 0, ∃ B, w785182 d ε B) ∧
    (v447140 ↔ ∀ d, ∀ ε > 0, ∃ c > 0, w425401 d ε c) ∧ (w367007 ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, w385284 d ε B) ∧
    (w794947 ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, w571842 d ε B) ∧
    (w506683 ↔ ∀ d m r, m ∣ d → d < m * (d - 2) → ∀ ε > 0, ∃ B, w477382 d m r ε B) ∧
    (w180322 ↔ ∀ d m, 3 ≤ d → 0 < m → ∀ ε > 0, ∃ B, w960420 d m ε B) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩

end w439130.w705092

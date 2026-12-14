module
public import P.M73293

@[expose] public section

noncomputable section

namespace w387988.w514921

open NumberField IsDedekindDomain Module Polynomial w351061 IntermediateField

open scoped Classical in
def w636613 (z : ℂ) : ℝ :=
  if h : IsAlgebraic ℚ z then
    haveI : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
    haveI : NumberField ℚ⟮z⟯ := ⟨⟩
    ht (IntermediateField.AdjoinSimple.gen ℚ z)
  else 0

def w775338 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def w890436 : Prop :=
  ∃ M : ℕ, ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def w136425 : Prop := w814531 → w775338

def w940414 : Prop := w814531 → w890436

def w025367 : Prop := w775338 → w890436

def w001274 : Prop :=
  ∀ f : ℚ[X], f ≠ 0 → ∃ (c : ℤ) (s : ℚ) (g : ℤ[X]), Squarefree c ∧ s ≠ 0 ∧ g.IsPrimitive ∧
    f = Polynomial.C ((c : ℚ) * s ^ 2) * g.map (Int.castRingHom ℚ)

def w830204 : Prop :=
  ∀ (r J : ℕ) (c : ℤ) (g : ℤ[X]), Squarefree c → g.IsPrimitive → g.natDegree ≤ r → r < J →
    (∀ i : ℕ, i < J → IsSquare (c * g.eval (i : ℤ))) → c ∣ (r.factorial : ℤ)

def w614814 : Prop :=
  ∀ c m : ℤ, m ≠ 0 → IsSquare (c * m) → w711968 c m

def w484205 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable → g.discr ≠ 0

def w827589 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log 2 +
      (2 * (g.natDegree : ℝ) - 2) * Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure

def w864511 : Prop :=
  ∀ g : ℤ[X], g.IsPrimitive → g ≠ 0 →
    Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((g.natDegree : ℝ) + 1) *
      ((g.map (Int.castRingHom ℂ)).roots.map
        fun z => ((minpoly ℚ z).natDegree : ℝ) * w636613 z).sum

def w776571 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (i D : ℤ)
      (v : HeightOneSpectrum (𝓞 F)), aeval x g = 0 → g.leadingCoeff * g.discr ∣ D →
    g.eval i ≠ 0 → w711968 D (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (D : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def w602696 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (J : ℕ) (D : ℤ), D ≠ 0 →
    g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ w711968 D (g.eval (i : ℤ))) →
      w372658 (w596286 J) x ≤
        Real.log |(D : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def w414172 : Prop :=
  w376146 → w084389 → w776571 → w602696

def w698963 : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (g : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ w711968 D (g.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def w558184 : Prop :=
  w814531 → w237988 → w602696 → w602345 → w315970 →
    w698963

def w356243 : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, r < J ∧ ∃ B : ℝ, ∀ (g : ℤ[X]) (c : ℤ), g.IsPrimitive → g.natDegree ≤ r →
    g.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ w711968 c (g.eval (i : ℤ))) →
      (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B

def w735016 : Prop :=
  w698963 → w864511 → w827589 → w483628 → w977479 →
    w356243

def w637792 : Prop :=
  w356243 → w001274 → w830204 → w614814 →
    w484205 → w775338

end w387988.w514921

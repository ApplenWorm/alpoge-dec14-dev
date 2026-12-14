import P.M94533

namespace w439130.w060234

open NumberField IsDedekindDomain Module Polynomial Real w351061

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

noncomputable def w370835 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w770286 (D : ℕ) (ε : ℝ) (A : ℕ) : Prop := 0 ≤ ε ∧ ε ≤ A ∧ ∀ d ≤ D, w588642 d ε A

def w171413 (N : ℕ) : ℕ := 2 * (N ^ N) ^ 2 * (N ^ N + 1)

noncomputable def w632735 (F : Type) [Field F] [NumberField F] (D : ℕ) (ε : ℝ) (A : ℕ) (N : ℝ) : ℝ :=
  (1 + ε) * N + A * (1 + w171413 D * (log |(discr F : ℝ)| + finrank ℚ F * N))

def w806480 (m n D A : ℕ) : ℕ :=
  (2 * n + 2 * m * D) * (2 + A + A * w171413 D * D) + m * D ^ 2 * (D + 2 + 2 * D * w171413 D)

def w330760 (m n d A : ℕ) : ℕ := 2 ^ n * (n * w806480 m n (m * n.factorial * d) A + 1)

def w938936 (n : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (a b c d u : F) (g : (v.valuation F).valuationSubring[X]), a * d - b * c ≠ 0 ∧
    g.map (ValuationSubring.subtype _) =
      C u * ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * (C a * X + C b) ^ i * (C c * X + C d) ^ (n - i) ∧
    (g.map (IsLocalRing.residue _)).Separable ∧ n ≤ (g.map (IsLocalRing.residue _)).natDegree + 1

noncomputable def v746314 (m : ℕ) (f : F[X]) (t c : F) : F[X] :=
  C (t ^ (m * f.natDegree))⁻¹ * f.comp (C (t ^ m) * X + C c)

def w103346 (m : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ t c, t ≠ 0 ∧ (∀ i, v.valuation F ((v746314 m f t c).coeff i) ≤ 1) ∧
    v.valuation F (v746314 m f t c).discr = 1

def w055469 (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, (∀ a ∈ [(C • W).a₁, (C • W).a₂, (C • W).a₃, (C • W).a₄, (C • W).a₆],
    v.valuation F a ≤ 1) ∧ v.valuation F (C • W).Δ = 1

def w617055 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (f : F[X]) (ε : ℝ) (A : ℕ) (x : Fin 4 → K),
  w770286 (n ^ 4 * finrank ℚ F) ε A → f.natDegree ≤ n → (∀ v ∉ S, w938936 n f v) → Function.Injective x →
  (∀ i, aeval (x i) f = 0) → ht ((x 0 - x 2) * (x 1 - x 3) / ((x 0 - x 3) * (x 1 - x 2))) ≤
    w632735 F (n ^ 4 * finrank ℚ F) ε A (w370835 S)

def w150093 (B : ℕ → ℕ → ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (f : F[X]), P (f.natDegree.factorial * finrank ℚ F) → m ≠ 0 →
  f.Monic → (∀ v ∉ S, w103346 m f v) → ∃ t c, t ≠ 0 ∧ ∀ i, ht ((v746314 m f t c).coeff i) ≤
    B m f.natDegree (finrank ℚ F) * (1 + w370835 S + log |(discr F : ℝ)|)

def w192850 (B : ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), P (6 * finrank ℚ F) →
  (∀ v ∉ S, w055469 W v) → ∃ C : WeierstrassCurve.VariableChange F, (C • W).a₁ = 0 ∧ (C • W).a₃ = 0 ∧
    ∀ a ∈ [(C • W).a₂, (C • W).a₄, (C • W).a₆],
      ht a ≤ B (finrank ℚ F) * (1 + w370835 S + log |(discr F : ℝ)|)

def v394459 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (W : WeierstrassCurve F) [W.IsElliptic] (ε : ℝ) (A : ℕ),
  (w770286 (6 * finrank ℚ F) ε A → (∀ v ∉ S, w055469 W v) →
    ht W.j ≤ 6 * w632735 F (6 * finrank ℚ F) ε A (w370835 S + log 2) + 10) ∧
  (w770286 (finrank ℚ F) ε A → W.twoTorsionPolynomial.toPoly.Splits → (∀ v ∉ S, v.valuation F W.j ≤ 1) →
    ht W.j ≤ 6 * ((1 + ε) * (w370835 S + log 2) + A * (1 + log |(discr F : ℝ)|)) + 10)

def v918386 : Prop := w617055 ∧ v394459 ∧
  (∀ ε A, w150093 (w330760 · · · A) (w770286 · ε A) ∧
    w192850 (2 * w330760 2 3 · A) (w770286 · ε A)) ∧
  (w635674 → ∃ B : ℕ → ℕ, Computable B ∧ w150093 (fun m n d => B (m + n + d)) (fun _ => True) ∧
    w192850 B fun _ => True)

end w439130.w060234

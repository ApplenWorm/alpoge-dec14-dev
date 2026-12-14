import P.M76491

section

noncomputable section
namespace w403962.w759676
open MvPolynomial IntermediateField

abbrev w222586 (s : ℕ) := MvPolynomial (Fin s) ℤ

abbrev w932981 (s : ℕ) := FractionRing (w222586 s)

abbrev w384117 (s : ℕ) := AlgebraicClosure (w932981 s)

abbrev w658516 (s : ℕ) := integralClosure (w222586 s) (w384117 s)

abbrev w246491 (s : ℕ) := IntermediateField (w932981 s) (w384117 s)

abbrev v671116 {s : ℕ} : w222586 s →+* w658516 s := algebraMap (w222586 s) (w658516 s)

def w577011 {s : ℕ} (K : w246491 s) (i : Fin s) : K :=
  algebraMap (w932981 s) K (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X i))

def v489348 (X b : ℕ) {s : ℕ} (y : w658516 s) : Prop :=
  ∀ (χ : w658516 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (v671116 (MvPolynomial.X i))‖ ≤ r) →
    ‖χ y‖ ≤ (X * r) ^ b

def w046834 (X b : ℕ) {s : ℕ} {K : w246491 s} (f : K) : Prop :=
  ∃ y z : w658516 s, (y : w384117 s) ∈ K ∧ (z : w384117 s) ∈ K ∧ v489348 X b y ∧ v489348 X b z ∧
    z ≠ 0 ∧ (f : w384117 s) * z = y

structure w297992 {s : ℕ} (K : w246491 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (w577011 K j) = if i = j then 1 else 0

def w297992.w294856 {s : ℕ} {K : w246491 s} (𝒟 : w297992 K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

def w689631 : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (v721114 X a P → a ≤ b → v721114 X b P) ∧ (v721114 X b P → v721114 X b (-P)) ∧
    (v721114 X a P → v721114 X b P' → v721114 X (max a b + 1) (P + P')) ∧
    (v721114 X a P → v721114 X b P' → v721114 X (a + b) (P * P')) ∧
    (∀ i, v721114 X b P → v721114 X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), v721114 X a P → (∀ i, v721114 X b (Q i)) →
      v721114 X (a + a * b) (aeval Q P)

def w287648 : Prop :=
  ∀ (s X a b : ℕ) (y y' : w658516 s), 2 ≤ X →
    (v489348 X a y → a ≤ b → v489348 X b y) ∧ (v489348 X b y → v489348 X b (-y)) ∧
    (v489348 X a y → v489348 X b y' → v489348 X (max a b + 1) (y + y')) ∧
    (v489348 X a y → v489348 X b y' → v489348 X (a + b) (y * y')) ∧
    (∀ P : w222586 s, v721114 X b P → v489348 X b (v671116 P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → w658516 s), v721114 X a P →
      (∀ i, v489348 X b (v i)) → v489348 X (a + a * b) (aeval v P)) ∧
    ∀ (φ : w384117 s ≃ₐ[w932981 s] w384117 s) (hφ : IsIntegral (w222586 s) (φ y)), v489348 X b y →
      v489348 X b (⟨φ y, hφ⟩ : w658516 s)

def w997316 : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : w658516 s →+* ℂ, ∀ i, χ (v671116 (MvPolynomial.X i)) = t i

def w075802 : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (w658516 s)) (y : w658516 s), 2 ≤ X → q.Monic →
    (∀ k, v489348 X b (q.coeff k)) → q.IsRoot y → v489348 X (b + 1) y

def w482196 : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (w658516 s)) (χ : w658516 s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → w658516 s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def w567295 : Prop :=
  ∀ (s : ℕ) (q : Polynomial (w658516 s)) (χ : w658516 s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def w740872 : Prop :=
  ∀ (X b s : ℕ) (P : w222586 s), 2 ≤ X → v489348 X b (v671116 P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ v721114 X (b + s * b) P

def w297708 : Prop := w997316 → w740872

def w999631 : Prop :=
  ∀ (X b N s : ℕ) (K : w246491 s) [FiniteDimensional (w932981 s) K] (y : w658516 s)
    (hy : (y : w384117 s) ∈ K),
    2 ≤ X → Module.finrank (w932981 s) K ≤ N → v489348 X b y →
    w901085 X ((s + 1) * (N * b + N)) (minpoly (w222586 s) y) ∧
    (minpoly (w222586 s) y).natDegree ≤ N ∧
    (∃ P : w222586 s, algebraMap (w222586 s) (w932981 s) P = Algebra.trace (w932981 s) K ⟨y, hy⟩ ∧
      v489348 X (b + N) (v671116 P)) ∧
    ∃ (P : w222586 s) (y' : w658516 s), (y' : w384117 s) ∈ K ∧ v671116 P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      v489348 X (2 * (N * b + N)) (v671116 P) ∧ v489348 X (2 * (N * b + N)) y'

def w009733 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : w658516 s), 2 ≤ X → s ≤ b → v489348 X b Θ → (minpoly (w222586 s) Θ).natDegree ≤ b →
    ∃ ν : w222586 s, ν ≠ 0 ∧ v721114 X (G b) ν ∧
      (∃ e : Polynomial (w222586 s),
        Polynomial.aeval Θ (minpoly (w222586 s) Θ).derivative * Polynomial.aeval Θ e =
          v671116 (ν ^ 2)) ∧
      ∀ y : w658516 s, (y : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ → v489348 X b y →
        ∃ e : Polynomial (w222586 s), w901085 X (G b) e ∧ v671116 ν * y = Polynomial.aeval Θ e

def w352716 : Prop :=
  ∀ (s : ℕ) (K : w246491 s) [FiniteDimensional (w932981 s) K], Nonempty (w297992 K)

def v389074 : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R)
    (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def w945755 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : w246491 s) [FiniteDimensional (w932981 s) K] (𝒟 : w297992 K), 2 ≤ X → s ≤ b →
    Module.finrank (w932981 s) K ≤ b →
    (∀ f : K, w046834 X b f → w046834 X b f⁻¹ ∧ ∀ i, w046834 X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, w046834 X b (v a)) → w046834 X (G b) (𝒟.w294856 v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b →
      (∀ i, w046834 X b (v i)) → v721114 X b P → w046834 X (G b) (aeval v P)

def w742051 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : w658516 s) (𝒟 : w297992 (w932981 s)⟮(Θ : w384117 s)⟯)
    (v : Option (Fin s) → (w932981 s)⟮(Θ : w384117 s)⟯) (j : Fin s),
    2 ≤ X → s ≤ b → v489348 X b Θ → (minpoly (w222586 s) Θ).natDegree ≤ b →
    (∀ o, w046834 X b (v o)) → 𝒟.w294856 (fun i => v (some i)) ≠ 0 →
    𝒟.w294856 (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, v721114 X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0

def w722575 : Prop := w287648 → w740872 → w999631

end w403962.w759676

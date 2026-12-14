import P.M97494

section

noncomputable section
namespace w403962.w820376.w552837
open Polynomial NumberField

def v739766 {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((v622635 (w759676.w913974 d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (v622635 (w759676.w913974 d x₀))))

def w650034 {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ w488361 γ, PowerSeries.coeff 0 f = 0 → f = 0

def w481404 {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def w735179 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  w650034 (w759676.w913974 d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    v622635 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (v739766 x₀ u)

def w780319 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ)
    (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      w650034 (w759676.w913974 d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (w481404 (w759676.w913974 d x₀) u f : F) ≤ 1) →
    w (v739766 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (v739766 x₀ u) ≤
      min (w x₀) (w (1 - x₀)) ∧ ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
        (∀ f ∈ 𝒮, MvPolynomial.eval (w759676.w913974 d x₀) f ≠ 0 → padicNorm q (w481404
            (w759676.w913974 d x₀) u f - ρ * padicValRat q (MvPolynomial.eval
                (w759676.w913974 d x₀) f)) < 1) →
        w x₀ = 1 → w (v739766 x₀ u) < 1

def w203301 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d →
      LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, w650034 (w759676.w913974 d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (v739766 x₀ (v b))).det ≠ 0

def w635145 : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, w868657 q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧
      w868657 q x ((C' * V) a₀) ∧ ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def w846818 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, w650034 (w759676.w913974 d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (w759676.w913974 d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (w759676.w913974 d x₀) f ∧ ∀ b, V b l / x l =
      w481404 (w759676.w913974 d x₀) (v b) f) →
  w360535 x V (s * (w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| /
      d) - w006416 d)

def w005691 : Prop := w874400 → w951292 → w735179
def w303314 : Prop := w874400 → w735179 → w704203 → w202056 →
    w780319
def w139955 : Prop := w735179 → w203301
def w903060 : Prop := w780319 → w203301 → w635145 → w846818
def w039410 : Prop := w874400 → w846818 → v625783

theorem w598832 (h₀ : w107927) (h₁ : w874400) (h₂ : w569701) (h₃ : w558153)
    (h₄ : w693130)
    (h₅ : w764074) (h₆ : w005691) (h₇ : w303314) (h₈ : w139955)
    (h₉ : w635145)
    (h₁₀ : w903060) (h₁₁ : w039410) : v625783 :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have w454279 := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ w454279 roots.1 roots.2) (h₈ w454279) h₉)

end w403962.w820376.w552837

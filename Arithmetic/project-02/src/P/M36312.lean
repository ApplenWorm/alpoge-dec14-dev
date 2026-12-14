import P.M67895

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial

def w891010 (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def w683979 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def w521411 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, w923389 m (aeval Φ (aeval G η)) η ∧ w923389 m (aeval G (aeval Φ η)) η

def w701582 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k : ℕ) (s : Fin r → 𝓞 F) (ℓ H T : ℝ), 0 < m → m ≤ k →
  (∀ x : 𝓞 F, w780992 m x → ∃ P, w923389 m (w576920 s P) (C x) ∧ w465618 ℓ k P (Real.exp T * house (x : F) + Real.exp H)) →
  Nonempty (w579768 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H T)
def w701390 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Δ : 𝓞 F) (G : ℝ), Δ ≠ 0 →
  16 * finrank ℚ F * w640820 F * house (Δ : F) ≤ G → ∃ b, w824881 b G ∧ ∀ i, Δ ∣ b i
def w114055 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * w740804 F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * v436608 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    v381033 s ℓ (2 * 10 ^ 6 * v436608 F ^ 2 * (w740804 F + Real.log (K + 1)))

def w272917 : Prop := w482603 → w468283 → w093355 → w114055
def w552213 : Prop := w567924 → w074755 → w039018
def w208832 : Prop := w567924 → w074755 → w409497
def w064096 : Prop := w196673 → w445581
def w635604 : Prop := w445581 → w897295
def w887806 : Prop := w567924 → w074755 → w039018 → w409497 → w897295 → w268068
def w828221 : Prop := w567924 → w538062
def w231784 : Prop := w567924 → w268068 → w538062 → w101420
def w500057 : Prop := w114055 → w567924 → w101420 → w701582 → w894115
def w673687 : Prop := w437652 → w520344 → w225708
def w093169 : Prop := w437652 → w332718

end w439130.w906888

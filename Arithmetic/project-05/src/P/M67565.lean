module
public import P.M13480

@[expose] public section

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial

abbrev w420116 (q N : ℕ) : Type := {μ : Fin q → Fin (N + 1) // ∑ i, (μ i : ℕ) = N}

def w420116.v896921 {q N : ℕ} (μ : w420116 q N) : Fin q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (μ.1 i : ℕ)

def w996708 {K : Type} [CommRing K] {q N : ℕ} (e : w420116 q N → MvPolynomial (Fin q) K) :
    Matrix (w420116 q N) (w420116 q N) K :=
  Matrix.of fun μ k => (e k).coeff μ.v896921

def w681076 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ∑ μ ∈ p.support, v (p.coeff μ)

def w021005 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ⨆ μ : p.support, v (p.coeff μ)

end w439130.v861911.w063824

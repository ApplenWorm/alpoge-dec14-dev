module
public import P.M99851

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial IsDedekindDomain NumberField

variable {g M : ℕ}

def w450659 (hM : 0 < M) : w935068 g M :=
  (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

def w944897 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (c : w935068 g M) :
    w508860 hM ρ :=
  ⟨ρ (X c) / ρ (X (w450659 hM)), IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩

def w587932 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [Algebra (w508860 hM ρ) K'] (a : w935068 g M → L') : K' :=
  ∑ c, algebraMap L' K' (a c) * algebraMap (w508860 hM ρ) K' (w944897 hM ρ c)

def w481207 {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
    {n : ℕ} (w' : HeightOneSpectrum (𝓞 L')) (u : Fin n → K') (O : ValuationSubring K') : Prop :=
  ∀ P : MvPolynomial (Fin n) L', aeval u P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1

def w669031 (L : Type) [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ) :
    Ideal (MvPolynomial (w935068 g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    fun c z => ε c * w304546 M τ z (σ c))

def w029429 {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ s (fun c => ε c * w304546 M τ z (σ c)) P

open Classical in
def w692027 {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  if h : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 then
    w029429 s τ σ ε h.choose.1 z / w029429 s τ σ ε h.choose.2 z
  else 0

def w248793 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} (m : w219925 L (w508860 hM ρ) g)
    (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (z : Fin g → ℂ) : ℂ :=
  w692027 s τ σ ε ρ ((m.coeff : w508860 hM ρ) : F) z *
    (Matrix.of fun j k : Fin g =>
      fderiv ℂ (w692027 s τ σ ε ρ ((m.coord j : w508860 hM ρ) : F)) z
        (Pi.single k 1)).det

end w439130.w611278

module
public import P.M33198

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial

def w923195 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w137641 τ' → w760747 M τ τ' →
    ∃ γ, w809394 M γ ∧ τ' = w004090 γ τ

def w744474 (g M : ℕ) : Prop :=
  ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    w809394 M γ → w137641 τ → w004090 γ τ = τ → γ = 1 ∨ γ = -1

def w041643 (g M : ℕ) [NeZero M] : Prop :=
  (∃ s, w867966 s ∧ w940067 (g := g) M s ∉ w341971 g M) ∧
    ∀ s, w867966 s →
      Algebra.Smooth ℂ
        (Localization.Away (Ideal.Quotient.mk (w341971 g M) (w940067 M s)))

def w325996 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    w923195 g M ∧ w744474 g M ∧
      (haveI : NeZero M := ⟨hM.ne'⟩; w041643 g M)

def w323473 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → w137641 τ →
      (w105714 γ τ).det ≠ 0 ∧ w137641 (w004090 γ τ)

def w365179 : Prop :=
  ∀ (g : ℕ) (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → δ ∈ symplecticGroup (Fin g) ℤ → w137641 τ →
      w004090 (γ * δ) τ = w004090 γ (w004090 δ τ) ∧
        w004090 (-γ) τ = w004090 γ τ

def w405913 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → w137641 τ → w004090 γ τ = τ →
      ∃ k : ℕ, 0 < k ∧ γ ^ k = 1

def w139830 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Matrix ι ι ℤ) (n k : ℕ), 3 ≤ n → 0 < k →
    γ ^ k = 1 → w823174 n γ → γ = 1

def w092592 (g M : ℕ) : Prop :=
  ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, w809394 M γ →
    w823174 3 γ ∨ w823174 3 (-γ)

def w825732 : Prop :=
  ∀ (g M : ℕ) (c : w935068 g M) (τ Δ : Matrix (Fin g) (Fin g) ℂ), Δ.IsSymm →
    DifferentiableOn ℂ (fun t : ℂ => w667951 M (τ + t • Δ) c) {t | w137641 (τ + t • Δ)}

def w576651 : Prop :=
  ∀ g M : ℕ, (w341971 g M).IsPrime

def w132348 : Prop :=
  w825732 → w576651

def w617367 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (w : B) (u : A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) → IsUnit u →
      algebraMap A B u = w ^ k → Algebra.adjoin A {w} = ⊤ → Algebra.Etale A B

def w390246 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (ι : Type) [Finite ι] (w : ι → B) (u : ι → A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) →
      (∀ i, algebraMap A B (u i) = w i ^ k) → Ideal.span (Set.range u) = ⊤ →
      (∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i) →
      Algebra.adjoin A (Set.range w) = ⊤ → Algebra.Etale A B

def w278806 : Prop :=
  w617367 → w390246

end w439130.w611278


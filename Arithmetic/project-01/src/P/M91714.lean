import P.M82759

noncomputable section

open MvPolynomial w341306

namespace w675311

def w379608 {σ : v088177} {A J' : Type} [CommRing A] (G' : J' → v288669 σ.N' A) (P P₂ : w689945 σ A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) x, w662836 (gen G') φ x → ∀ β β', eval₂ φ x (P.h β) ≠ 0 → eval₂ φ x (P₂.h β') ≠ 0 →
    ∀ w, (∀ a, w a ∈ v466447 (gen G') φ x) → P₂.v489398 φ β' x w = P.v489398 φ β x w

def w490007 {σ : v088177} (J : Type) {J' : Type} (ϑ : v512374 σ J') : Prop := w507061 J J' fun p U _ G' P =>
  ∀ (G₂ : (Fin p → ℂ) → J → w704041 σ.N) P₂, v372544 U G₂ G' P₂ → (∀ y ∈ U, w379608 (G' y) (P y) (P₂ y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), ‖v858917 ϑ G' P₂ y v‖ = ‖v858917 ϑ G' P y v‖

def w352521 : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : v088177) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : v821188 σ.N' J') (ϑ : v512374 σ J') (ν : (J' → w704041 σ.N') → w689945 σ ℂ → ℝ),
    w869881 (σ.r * σ.n) σ.d' 0 0 c θ ∧ w146806 J u u' θ ϑ ν ∧ w490007 J ϑ

end w675311

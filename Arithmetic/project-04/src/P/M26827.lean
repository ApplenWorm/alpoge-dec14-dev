module
public import P.M06334
public import P.M87428

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField

def w882770 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], w106222 k K →
  ∀ x : K, (∀ O : ValuationSubring K, w358831 k K O → x ∈ O) → x ∈ Set.range (algebraMap k K)

def w997944 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (t x : K),
  x ∈ w848205 k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x

def w330185 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w106222 k K →
  ∀ t : K, Transcendental k t → KaehlerDifferential.D k K t ≠ 0 ∧
    ∀ w : Ω[K⁄k], ∃ s : K, w = s • KaehlerDifferential.D k K t

def w674256 : Prop := w330185 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  w106222 k K → 2 ≤ w236986 k K → ∃ (s₁ s₂ : Ω[K⁄k]) (t : K), w523726 k K s₁ ∧ w523726 k K s₂ ∧
    s₂ ≠ 0 ∧ s₁ = t • s₂ ∧ Transcendental k t

def w003775 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w106222 k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (e : Fin m → K), LinearIndependent k⟮t⟯ e ∧
    Submodule.span k⟮t⟯ (Set.range e) = ⊤ ∧ ∀ x : K, x ∈ w848205 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l

def w397707 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w106222 k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (f : Fin m → K), LinearIndependent k⟮t⟯ f ∧
    Submodule.span k⟮t⟯ (Set.range f) = ⊤ ∧ ∀ x : K, x ∈ w780280 k K t ↔ ∃ a b : Fin m → k[X],
      (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l

def w740362 : Prop := v773007 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  w106222 k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (e f : Fin m → K),
    LinearIndependent k⟮t⟯ e → Submodule.span k⟮t⟯ (Set.range e) = ⊤ →
    (∀ x : K, x ∈ w848205 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l) →
    LinearIndependent k⟮t⟯ f → Submodule.span k⟮t⟯ (Set.range f) = ⊤ →
    (∀ x : K, x ∈ w780280 k K t ↔ ∃ a b : Fin m → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l) →
    ∃ (ω : Fin m → K) (d : Fin m → ℤ), w707386 k K t ω d

def w754425 : Prop := w882770 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  w106222 k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (ω : Fin m → K) (d : Fin m → ℤ),
    w707386 k K t ω d → ∃ (ω' : Fin m → K) (d' : Fin m → ℤ) (l₀ : Fin m), w678223 k K t ω' d' l₀

end w439130.w843312

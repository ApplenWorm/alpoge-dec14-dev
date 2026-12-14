module
public import P.M06667
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField

def w790076 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ O : ValuationSubring K, w358831 k K O →
    (∃ x : K, x ∉ O) → ∃ π : K, v022011 K O π

def w477040 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), w358831 k K O →
    v022011 K O π → ∀ u ∈ O, w189505 k K π u ∈ O

def w867230 : Prop := w477040 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), w358831 k K O →
    v022011 K O π → ∀ s : K,
      w716075 k K O (s • KaehlerDifferential.D k K t) ↔ s / w189505 k K t π ∈ O

def w666997 : Prop := w477040 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (t : K) (P : k[X]) (O : ValuationSubring K) (π : K), Transcendental k t → FiniteDimensional k⟮t⟯ K →
    Irreducible P → v607959 k K t P O → v022011 K O π →
      w189505 k K t π * aeval t P / π ∈ O ∧ π / (w189505 k K t π * aeval t P) ∈ O

def w562101 : Prop := ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] [CommRing B] [IsDomain B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra ℚ A] (p : Ideal A)
  [p.IsMaximal] (P : Ideal B) [P.IsPrime] (e : ℕ), p ≠ ⊥ → 0 < e → P ^ e ∣ p.map (algebraMap A B) →
    ¬ P ^ (e + 1) ∣ p.map (algebraMap A B) → ¬ P ^ e ∣ differentIdeal A B

def w373133 : Prop := w562101 → w790076 → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K] (t : K) (P : k[X]), Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ x ∈ w884485 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      ∀ O : ValuationSubring K, v607959 k K t P O → ∀ π : K, v022011 K O π → s * aeval t P / π ∈ O

def w976388 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (P : k[X]),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ O : ValuationSubring K, v607959 k K t P O → w716075 k K O (s • KaehlerDifferential.D k K t)) ↔
      ∀ x ∈ w884485 k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b

def w785204 : Prop := w790076 → w477040 → w867230 → w666997 →
  w562101 → w373133 → w976388

end w439130.w843312

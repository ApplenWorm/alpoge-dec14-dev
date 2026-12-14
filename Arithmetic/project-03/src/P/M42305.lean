module
public import P.M37356
public import P.M23106
public import P.M08993

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g : ℕ}

def w951984 (g : ℕ) : Type := FractionRing (w034115 g)

instance w951984.v336297 : Field (w951984 g) := inferInstanceAs (Field (FractionRing (w034115 g)))

instance w951984.v421455 : Algebra (w034115 g) (w951984 g) :=
  inferInstanceAs (Algebra (w034115 g) (FractionRing (w034115 g)))

instance w951984.w181825 : IsFractionRing (w034115 g) (w951984 g) :=
  inferInstanceAs (IsFractionRing (w034115 g) (FractionRing (w034115 g)))

instance w951984.w427725 : Algebra ℂ (w951984 g) :=
  ((algebraMap (w034115 g) (w951984 g)).comp (algebraMap ℂ (w034115 g))).toAlgebra

instance w951984.w566363 : IsScalarTower ℂ (w034115 g) (w951984 g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance w951984.w806901 : Algebra ℚ (w951984 g) :=
  ((algebraMap (w034115 g) (w951984 g)).comp (algebraMap ℚ (w034115 g))).toAlgebra

instance w951984.w700357 : IsScalarTower ℚ (w034115 g) (w951984 g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def w677134 (d : ℕ) (x : w951984 g) : Prop :=
  ∃ (e : ℕ) (P Q : w034115 g), Q ≠ 0 ∧ w912376 (d + e) P ∧ w912376 e Q ∧
    x * algebraMap (w034115 g) (w951984 g) Q = algebraMap (w034115 g) (w951984 g) P

namespace Cone

variable (𝒞 : Cone)

abbrev w708171 : Type := MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ ⧸ 𝒞.I

abbrev w353766 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : 𝒞.w708171 := Ideal.Quotient.mk 𝒞.I G

abbrev v036195 (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : Type := Localization.Away (𝒞.w353766 u)

def w542244 {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) u - MvPolynomial.C ω}

abbrev w420708 {M : ℕ} (w693887 : 𝒞.θ ≃ w935068 g M) (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  𝒞.w060533 w693887 (fun y => value y τ) τ

end Cone

structure w651927 (g M : ℕ) where
  cone : Cone
  w693887 : cone.θ ≃ w935068 g M
  w322887 : cone.Φ ≃ Frame g M
  value : cone.η → Matrix (Fin g) (Fin g) ℂ → ℂ
  c : ℕ
  w444814 : 0 < c
  k₁_eq : cone.k₁ = w277345 g
  w207695 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    (∀ G ∈ cone.I, aeval (cone.w420708 w693887 value τ) G = 0) ∧
    (∃ α, aeval (cone.w420708 w693887 value τ) (cone.Δ α) ≠ 0) ∧
    (∃ f, aeval (cone.w420708 w693887 value τ) (cone.W f) ≠ 0) ∧
    ∀ f, aeval (cone.w420708 w693887 value τ) (cone.W f) = c * w593078 M τ (w322887 f)
  ρ : MvPolynomial (cone.θ ⊕ cone.η) ℤ →+* w951984 g
  w442869 : RingHom.ker ρ = cone.I
  w527834 : ∀ a, ρ (X (Sum.inl a)) = algebraMap (w034115 g) (w951984 g) (w252331 M (w693887 a))
  w426594 : ∀ f, ρ (cone.W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M (w322887 f))
  D : (Fin g → w935068 g M) → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  w723425 : ∀ E, (D E).IsWeightedHomogeneous cone.v668546 (g + 2)
  w091052 : ∀ E, ρ (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E)
  root : MvPolynomial (cone.θ ⊕ cone.η) ℤ
  w950674 : root.IsWeightedHomogeneous cone.v668546 0
  w898745 : ρ root = algebraMap ℂ (w951984 g) (w794249 M)
  r : ℕ
  ch : Fin r → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  w598866 : ∀ k, (ch k).IsWeightedHomogeneous cone.v668546 (4 ^ g)
  w042816 : ∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ,
    (∀ σ, n σ ≠ 0 → w908040 σ) ∧
      ρ (ch k) = ∑ σ, (n σ : w951984 g) *
        algebraMap (w034115 g) (w951984 g) (w890875 M σ).1
  w825449 : ∀ k, ch k ∉ cone.I
  w442412 : ∀ F ∈ w666587 g M, ∃ (n : ℕ) (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ),
    0 < n ∧ ρ G = n * algebraMap (w034115 g) (w951984 g) F
  w841136 : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) k, ∃ (m : ℕ) (F : w034115 g),
    F ∈ w666587 g M ∧ ρ G * ρ (ch k) ^ m = algebraMap (w034115 g) (w951984 g) F
  w828218 : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) d,
    G.IsWeightedHomogeneous cone.v668546 d → w677134 d (ρ G)
  N₀ : ℕ
  w578742 : 0 < N₀
  smooth : ∀ N : ℕ, N₀ ∣ N → ∀ k, Algebra.Smooth ℤ (cone.v036195 (C (N : ℤ) * ch k))
  w191880 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun f =>
    algebraMap cone.w708171 (cone.v036195 (C (N : ℤ) * ch k)) (cone.w353766 (cone.W f))) = ⊤
  w748187 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun E =>
    algebraMap cone.w708171 (cone.v036195 (C (N : ℤ) * ch k)) (cone.w353766 (D E))) = ⊤
  w802952 : ∀ N : ℕ, N₀ ∣ N → ∀ k f, cone.W f ∉ cone.I →
    v160468.w114334 ℤ (fun s => algebraMap cone.w708171 (cone.v036195 (C (N : ℤ) * ch k))
      (cone.w353766 (X (Sum.inl (w693887.symm (w322887 f s))))))
      (algebraMap cone.w708171 (cone.v036195 (C (N : ℤ) * ch k)) (cone.w353766 (cone.W f)))
  Φ : Polynomial ℤ
  w497726 : Φ.Monic
  w892132 : Polynomial.aeval root Φ ∈ cone.I
  w054517 : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → (Φ.map (Int.castRingHom (ZMod p))).Separable
  k₁ : Fin r
  k₂ : Fin r
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
    Polynomial.aeval ω Φ = 0 →
    (cone.w542244 root ω).IsPrime ∧
    (∀ k', ch k' ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ cone.w542244 root ω) ∧
    (∀ f, cone.W f ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (cone.W f) ∉ cone.w542244 root ω) ∧
    (∀ E, D E ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (D E) ∉ cone.w542244 root ω) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (cone.θ ⊕ cone.η) k ⧸ cone.w542244 root ω)
      [Ideal.Quotient.mk (cone.w542244 root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
        Ideal.Quotient.mk (cone.w542244 root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]
  w860637 : ∀ α, ∃ k f E, cone.W f ∉ cone.I ∧ D E ∉ cone.I ∧ ch k * D E * cone.W f ∣ cone.Δ α
  w301045 : ∀ k f E,
    C (N₀ : ℤ) * ch k * D E * cone.W f ∈ (cone.I ⊔ Ideal.span (Set.range cone.Δ)).radical

def w931620 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → Nonempty (w651927 g M)

theorem w651927.v432604 {M : ℕ} (T : w651927 g M) : T.cone.v907411 g M :=
  ⟨T.k₁_eq, T.w693887, T.w322887, T.value, T.c, by exact_mod_cast T.w444814.ne', T.w207695⟩

end w439130.w611278

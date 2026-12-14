module
public import P.M08028

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w357961 w357961.w560388.w846893 MvPolynomial v160468

def w172283 : Prop :=
  ∀ (σ k : Type) [CommRing k] (w w' : σ → ℕ) (q : σ → Polynomial ℤ) (s : Finset σ),
    (∀ v, w v = 0 → v ∈ s ∧ (q v).Monic ∧ w' v = 0) →
    ∀ (d : ℕ) (G : MvPolynomial σ k), G.IsWeightedHomogeneous w d →
      ∃ G' : MvPolynomial σ k, G'.IsWeightedHomogeneous w d ∧
        G'.totalDegree ≤ d + ∑ v ∈ s, (q v).natDegree ∧
        G'.weightedTotalDegree w' ≤ G.weightedTotalDegree w' ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (z : σ → A),
          (∀ v, w v = 0 → Polynomial.aeval (z v) (q v) = 0) → aeval z G' = aeval z G

def w397933 : Prop :=
  ∀ (𝒞 : Cone) (y : 𝒞.η) (q : Polynomial (MvPolynomial 𝒞.θ ℤ)), 𝒞.wt y = 0 →
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I →
    ∀ (A : Type) [CommRing A] (z : 𝒞.θ ⊕ 𝒞.η → A), (∀ G ∈ 𝒞.I, aeval z G = 0) →
      Polynomial.aeval (z (.inr y)) (q.map constantCoeff) = 0

def w094601 : Prop :=
  ∀ (𝒞 : Cone) (k : Type) [Field k] (z : 𝒞.θ ⊕ 𝒞.η → k), (∀ G ∈ 𝒞.I, aeval z G = 0) →
    (∀ m, z (.inl m) = 0) → ∀ y, 0 < 𝒞.wt y → z (.inr y) = 0

def w416957 : Prop :=
  ∀ (𝒞 : Cone) (c : ℕ), 𝒞.w880395 c →
    ∀ (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] (x : D → w300491 p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
      (P : 𝒞.Φ → v129527 k 𝒞.depth), (∀ j, 𝒞.w884527 (x j)) → 𝒞.w894104 x g w P →
      ∃ P' : 𝒞.Φ → v129527 k 𝒞.depth, 𝒞.w894104 x g w P' ∧ ∀ f, (P' f).totalDegree ≤ w + c

def w435673 : Prop := w172283 → w397933 → w416957

def w902151 : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (x : w300491 p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
    (P : v129527 k 𝒞.depth), (∀ G ∈ 𝒞.I, aeval x G = 0) →
    P.IsWeightedHomogeneous (fun v => 𝒞.v668546 v.1.1 * p ^ v.1.2) w →
    weightedTotalDegree (fun v => v.1.2) P ≤ g → ev k _ x P ≠ 0 → ¬ p ∣ w ∨ p * g < w →
      ∃ m, (x (.inl m)).coeff 0 ≠ 0

def w507520 : Prop := w094601 → w902151

def w568376 : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] [Infinite k] [Finite D]
    (x : D → w300491 p (𝒞.θ ⊕ 𝒞.η) k) (g w m : ℕ) (P : 𝒞.Φ → v129527 k 𝒞.depth),
    (∀ j, ∃ a, (x j (.inl a)).coeff 0 ≠ 0) → 𝒞.w894104 x g w P →
      ∃ P' : 𝒞.Φ → v129527 k 𝒞.depth, 𝒞.w894104 x g (w + m) P'

def w581702 : Prop := w086711 → w568376

def w766978 : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (g w c : ℕ),
    root.IsWeightedHomogeneous 𝒞.v668546 0 → q.Monic → Polynomial.aeval root q ∈ 𝒞.I →
    (q.map (Int.castRingHom k)).Separable →
    (∀ ω : k, Polynomial.aeval ω q = 0 → 𝒞.w675346 p (𝒞.w878996 root ω) g w c) →
    ∀ (D : Type) [Finite D] (x : D → w300491 p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.w884527 (x j)) →
      ∃ P : 𝒞.Φ → v129527 k 𝒞.depth, 𝒞.w894104 x g w P

end w439130.w611278.w451509

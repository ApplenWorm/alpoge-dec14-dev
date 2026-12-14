module
public import P.M33740

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial v160468

structure Cone.w194004 (𝒞 : Cone) {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) {𝒮 : w192698 k} (𝒜 : v420879 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  w076330 : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  w163762 : Function.Surjective toBase
  w411791 : Function.Surjective w076330
  w990139 : RingHom.ker toBase = 𝒞.I
  w330403 : RingHom.ker w076330 = 𝒞.I.map (map (Int.castRingHom k)) ⊔ J
  w711992 : ∀ G, 𝒮.red (toBase G) = w076330 (map (Int.castRingHom k) G)
  w261796 : ∀ d, ∀ c ∈ 𝒮.grade d, ∃ G, G.IsWeightedHomogeneous 𝒞.v668546 d ∧ w076330 G = c
  index : 𝒮.Frame ↪ 𝒞.Φ
  w688782 : 𝒮.Frame → 𝒮.Coord → 𝒞.θ
  frame_eq : ∀ f i, 𝒮.frame f i = toBase (X (.inl (w688782 f i)))
  w295366 : ∀ f, 𝒮.jacobian f = toBase (𝒞.W (index f))
  w376142 : ∀ φ, φ ∉ Set.range index → w076330 (map (Int.castRingHom k) (𝒞.W φ)) = 0
  covers : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (α : 𝒞.A),
    IsUnit (x (𝒮.red (toBase (𝒞.Δ α)))) → 𝒜.v665085 x
  regular : ∀ (x : 𝒮.Red →ₐ[k] k) (α : 𝒞.A), x (𝒮.red (toBase (𝒞.Δ α))) ≠ 0 →
    𝒜.v703907 (x : 𝒮.Red →+* k) ∧ ∃ f, x (𝒮.red (𝒮.jacobian f)) ≠ 0

def Cone.w807485.w168935 {𝒞 : Cone} {k : Type} [Field k] {𝒮 : w192698 k} {𝒜 : v420879 𝒮}
    (ρ : 𝒞.w807485 𝒜) : 𝒞.w194004 ⊥ 𝒜 :=
  { ρ with w330403 := by rw [sup_bot_eq, ρ.w330403] }

def Cone.w878996 (𝒞 : Cone) (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) {k : Type} [Field k] (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  Ideal.span {map (Int.castRingHom k) root - C ω}

def Cone.w010200 (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (p₀ : ℕ),
    root.IsWeightedHomogeneous 𝒞.v668546 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → (q.map (Int.castRingHom (w080701.w702044 p))).Separable ∧
      ∀ ω : w080701.w702044 p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : w192698 (w080701.w702044 p)) (𝒜 : v420879 𝒮),
          Nonempty (𝒞.w194004 (𝒞.w878996 root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.v668546 p = (p * e + b : ℕ)

def Cone.w675346 (𝒞 : Cone) (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (g w c : ℕ) : Prop :=
  ∀ (D : Type) [Finite D] (x : D → w300491 p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.w884527 (x j)) →
    (∀ j, ∀ G ∈ J, aeval (fun l => (x j l).coeff 0) G = 0) →
      ∃ P : 𝒞.Φ → v129527 k 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.v668546 v.1.1 * p ^ v.1.2) w ∧
          (P f).totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0) ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.w884527 y →
          (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')) ∧
          ∀ f (t : WittVector p A), t.coeff 0 = 1 →
            ev k _ (fun l => t ^ 𝒞.v668546 l * y l) (P f) = ev k _ y (P f)

namespace v160468

def w176880 : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.w010200 g e b → 𝒞.v768034 g e b

def w107417 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone)
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : w192698 k) (𝒜 : v420879 𝒮)
    (ρ : 𝒞.w194004 J 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : w300491 p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
    (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), w221475 p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.w076330 (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def w392138 : Prop := w592181 → w107417

def w339908 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : w192698 k) (𝒜 : v420879 𝒮)
    (ρ : 𝒞.w194004 J 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : v129527 k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.v668546 v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.w076330 (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.w688782 f i))).coeff 1) P

def w650256 : Prop := w565247 → w339908

def w457625 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : w192698 k) (𝒜 : v420879 𝒮) (w : ℕ),
    Nonempty (𝒞.w194004 J 𝒜) → 0 < 𝒮.dim → 𝒮.v668546 p = w →
      𝒞.w675346 p J 𝒮.dim w c

def w616992 : Prop :=
  w592181 → w107417 → w339908 → w699625 → w457625

def w457157 : Prop := w457625 → w176880

end v160468

end w439130.w611278

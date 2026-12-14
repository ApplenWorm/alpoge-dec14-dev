module
public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

def w194980.w428298.w003172 {g n n' : ℕ} {ι B S R K J L : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : w194980 g n n' ι B S R K}
    (μ : 𝒟.w428298 J L) (r : ℕ) : Prop :=
  ∀ (z : Fin (r + 1) → 𝒟.v124024 n) (γ : Fin (r + 1) → L),
    (Matrix.of fun i j => μ.form (γ i) (𝒟.v690442 (z j))).det = 0

def w494858 : Prop :=
  ∀ (A κ η : Type) [CommRing A] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (j : η ↪ κ) (M : Matrix κ κ A),
    (∀ ρ : η → κ, (M.submatrix ρ j).det = 0) → M.det = 0

def w522642 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : w194980 g n n' ι B S R K)
    (μ : 𝒟.w428298 J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), μ.w003172 r →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.v157218 y (𝒟.v690442 z))) →
      μ.w774583 y β γ u = μ.w774583 y β γ u'

def w741393 : Prop := w494858 → w522642

def w192765 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : w194980 g n n' ι B S R K) (μ : 𝒟.w428298 J L),
    Module.rank R (𝒟.v124024 n) ≤ r + 1 → μ.w003172 r

def v719383 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : w194980 g n n' ι B S R K)
    (w767104 : w194980 g n n' ι B' S' R' K') (φ : 𝒟.w556910 w767104) (μ : 𝒟.w428298 J L)
    (μ' : w767104.w428298 J L) (u v : R') (f : σ → B) (W : B) (F : w114334 ℤ f W) (δ : B → R)
    (w287526 : Fin g → 𝒟.w382262) (ϖ : σ → Fin g → 𝒟.w382262) (δ' : B → R') (w778160 : Fin g → w767104.w382262)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ'.w003172 r →
    μ.v414766 μ' φ u v → w221475 p 𝒟.base 1 δ → 𝒟.w909234 p F δ w287526 ϖ →
    w221475 p (φ.w830426.comp 𝒟.base) 1 δ' → φ.w026080 p 1 δ' w778160 →
      eval₂ φ.w830426 (fun i => δ' (f i)) (μ.polynomial β γ w287526 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.w830426 (𝒟.base W) ^ (p * g) *
          μ'.w774583 (RingHom.id R') β γ fun a => μ'.v157218 (RingHom.id R') (w778160 a)

def w673684 : Prop := w155399 → v652689 → w204357 → w522642 → v719383

def w142632 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : w194980 g n n' ι B S R K) (μ : 𝒟.w428298 J L)
    (f f' : σ → B) (W W' : B) (F : w114334 ℤ f W) (F' : w114334 ℤ f' W') (δ : B → R)
    (w287526 w226659 : Fin g → 𝒟.w382262) (ϖ w778160 : σ → Fin g → 𝒟.w382262) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ.w003172 r →
    w221475 p 𝒟.base 1 δ → 𝒟.w909234 p F δ w287526 ϖ → 𝒟.w909234 p F' δ w226659 w778160 →
    w221475 p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * eval₂ y (fun i => η (f i)) (μ.polynomial β γ w287526 ϖ) =
        y (𝒟.base W) ^ (p * g) * eval₂ y (fun i => η (f' i)) (μ.polynomial β γ w226659 w778160)

def w552835 : Prop :=
  w155399 → v652689 → w204357 → w522642 → w142632

def w261628 : Prop :=
  ∀ (k G σ : Type) [Field k] [Infinite k] [CommRing G] [Algebra k G] (P Q : MvPolynomial σ G),
    (∀ t : σ → k, eval (fun i => algebraMap k G (t i)) P = eval (fun i => algebraMap k G (t i)) Q)
      → P = Q

def w978262 : Prop :=
  ∀ (k T σ : Type) [Field k] [Infinite k] [CommRing T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T), (∀ z : k, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def w493567 : Prop := w261628 → w978262

end w439130.w611278.v160468

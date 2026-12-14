module
public import P.M80466
public import P.M08993

@[expose] public section

namespace w439130.w611278.v160468

def w882967 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : w194980 g n n' ι B S R K) (ε : R)
    (δ : B → R), w221475 p 𝒟.base ε δ → ∀ c, ∃ δ' : S → K, w221475 p 𝒟.red (algebraMap R K ε) δ' ∧
      (∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) ∧
      ∀ v ∈ 𝒟.w360106 c, δ' v ∈ 𝒟.w667821 c

def w490839 : Prop := w925734 → w882967

def w143250 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] [CharP A p]
    (𝒟 : w194980 g n n' ι B S R K) (π : S →+* A) (h : S → A), w221475 p π 0 h →
    (∀ b, h (algebraMap B S b) = 0) → ∃ γ : Fin g → A,
      (∀ v, h v = ∑ a, π (𝒟.w452204 a v) ^ p * γ a) ∧
      ∀ a (m : ℕ) (u v : Fin m → S),
        (∀ b, ∑ i, u i * 𝒟.w452204 b (v i) = if a = b then 1 else 0) →
          γ a = ∑ i, π (u i) ^ p * h (v i)

def w191792 : Prop := w538460 → w143250

def w101962 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : w194980 g n n' ι B S R K) (ε : R)
    (δ : B → R), w221475 p 𝒟.base ε δ → ∃ δ' : S → K, 𝒟.w076961 p ε δ δ'

def w185662 : Prop := w882967 → w143250 → w101962

def w775346 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : w194980 g n n' ι B S R K) (ε : R)
    (δ : B → R) (δ' : S → K), 𝒟.w076961 p ε δ δ' → ∃ ϖ : Fin g → 𝒟.w382262, 𝒟.w026080 p ε δ ϖ

def w225597 : Prop := w977795 → w143250 → w775346

def v652689 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K B' S' R' K' I : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP K' p] [Fintype I]
    (𝒟 : w194980 g n n' ι B S R K) (w767104 : w194980 g n n' ι B' S' R' K') (φ : 𝒟.w556910 w767104)
    (ε : I → R) (δ : I → B → R) (ϖ : I → Fin g → 𝒟.w382262) (ε' : R') (δ' : B → R')
    (w778160 : Fin g → w767104.w382262) (t : I → R') (w : R'),
    (∀ i, 𝒟.w026080 p (ε i) (δ i) (ϖ i)) → φ.w026080 p ε' δ' w778160 →
    w * ε' = ∑ i, t i * φ.w830426 (ε i) →
    (∀ b, w * δ' b = ∑ i, t i * φ.w830426 (δ i b)) →
      ∀ a, ∃ z : w767104.v124024 n, w • ∑ c, φ.matrix c a ^ p • w778160 c =
        ∑ i, t i • φ.push (ϖ i a) + w767104.v690442 z

def w932736 : Prop := w143250 → v652689

def w215195 : Prop :=
  ∀ (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] (𝒟 : w194980 g n n' ι B S R K) (E : Derivation R K K) (c : ι),
    (∀ z ∈ 𝒟.w667821 c, E z ∈ 𝒟.w667821 c) →
      ∃ l : Fin g → K, (∀ a, l a ∈ 𝒟.w667821 c) ∧ ∀ z, E z = ∑ a, l a * 𝒟.field a z

def w704873 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : w194980 g n n' ι B S R K),
    ∃ Ψ : Fin g → 𝒟.w382262 →ₗ[R] 𝒟.w667821 𝒟.origin, (∀ b z, Ψ b (𝒟.v690442 z) = 0) ∧
      ∀ ε δ ϖ, 𝒟.w026080 p ε δ ϖ → ∀ a b,
        Ψ b (ϖ a) = algebraMap R _ (if a = b then ε else 0)

def w027827 : Prop := w658616 → w236795 → w215195 → w704873

def w204357 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : w194980 g n n' ι B S R K) (μ : 𝒟.w428298 J L)
    (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A)
    (N : Matrix (Fin g) (Fin g) A),
    μ.w774583 y β γ (fun a => ∑ c, N c a • u c) = N.det * μ.w774583 y β γ u

def w823876 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : w194980 g n n' ι B S R K)
    (μ : 𝒟.w428298 J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), Module.rank R (𝒟.v124024 n) ≤ r + 1 →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.v157218 y (𝒟.v690442 z))) →
      μ.w774583 y β γ u = μ.w774583 y β γ u'

def w560269 : Prop := w590003 → w823876

def w445305 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] [Fintype L] [Fintype σ]
    [Field A] (𝒟 : w194980 g n n' ι B S R K) (μ : 𝒟.w428298 J L) (ε : R) (δ₀ : B → R)
    (δ : σ → B → R) (w287526 : Fin g → 𝒟.w382262) (ϖ : σ → Fin g → 𝒟.w382262) (y : R →+* A) (t : σ → A)
    (e : 𝒟.w667821 𝒟.origin →+* A) (β : Fin r → J), μ.v265048 → 𝒟.w026080 p ε δ₀ w287526 →
    (∀ s, 𝒟.w026080 p 0 (δ s) (ϖ s)) → y ε ≠ 0 → (∀ a, e (algebraMap R _ a) = y a) →
    LinearIndependent A (fun b => μ.v157218 y (𝒟.v690442 (μ.func (β b)))) →
      ∃ γ, MvPolynomial.eval₂ y t (μ.polynomial β γ w287526 ϖ) ≠ 0

def w421721 : Prop := w704873 → w645806 → w445305

def w155399 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B R σ : Type) [CommRing B] [CommRing R] [CharP R p] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) (F : w114334 ℤ f W) (π : B →+* R) (δ : B → R),
    w221475 p π 1 δ →
      w221475 p π (π W ^ p) (F.w900221 p π δ) ∧ (∀ i, w221475 p π 0 (F.w293335 p π i)) ∧
      (∀ j, F.w900221 p π δ (f j) = 0) ∧
      (∀ i j, F.w293335 p π i (f j) = if i = j then π W ^ p else 0) ∧
      ∀ (A : Type) [CommRing A] [CharP A p] (x : R →+* A) (ε : A) (δ' : B → A),
        w221475 p (x.comp π) ε δ' → ∀ b, x (π W) ^ p * δ' b =
          ε * x (F.w900221 p π δ b) + ∑ i, δ' (f i) * x (F.w293335 p π i b)

def w992747 : Prop := w538460 → w155399

def w944289 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : w194980 g n n' ι B S R K)
    (Γ : 𝒟.v700250) (φ : 𝒟.w556910 𝒟) (t : Rˣ) (z : R) (δ : B → R) (ϖ : Fin g → 𝒟.w382262),
    (∀ d, ∀ v ∈ Γ.degree d, φ.onFun (𝒟.red v) = ((t ^ d : Rˣ) : R) • 𝒟.red v) →
    𝒟.w026080 p 1 δ ϖ → ∃ δ' : B → R, w221475 p (φ.w830426.comp 𝒟.base) 1 δ' ∧
      (∀ b ∈ Γ.w187836 1, δ' b = (t : R) ^ p * δ b + z * 𝒟.base b ^ p) ∧ φ.w026080 p 1 δ' ϖ

def w408024 : Prop := w024410 → w977795 → w944289

def v760179 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : w194980 g n n' ι B S R K)
    (w767104 : w194980 g n n' ι B' S' R' K') (φ : 𝒟.w556910 w767104) (μ : 𝒟.w428298 J L)
    (μ' : w767104.w428298 J L) (u v : R') (f : σ → B) (W : B) (F : w114334 ℤ f W) (δ : B → R)
    (w287526 : Fin g → 𝒟.w382262) (ϖ : σ → Fin g → 𝒟.w382262) (δ' : B → R') (w778160 : Fin g → w767104.w382262)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R' (w767104.v124024 n) ≤ r + 1 →
    μ.v414766 μ' φ u v → w221475 p 𝒟.base 1 δ → 𝒟.w909234 p F δ w287526 ϖ →
    w221475 p (φ.w830426.comp 𝒟.base) 1 δ' → φ.w026080 p 1 δ' w778160 →
      MvPolynomial.eval₂ φ.w830426 (fun i => δ' (f i)) (μ.polynomial β γ w287526 ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.w830426 (𝒟.base W) ^ (p * g) *
          μ'.w774583 (RingHom.id R') β γ fun a => μ'.v157218 (RingHom.id R') (w778160 a)

def w731825 : Prop := w155399 → v652689 → w204357 → w823876 → v760179

def w954337 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [IsDomain R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : w194980 g n n' ι B S R K) (μ : 𝒟.w428298 J L)
    (f f' : σ → B) (W W' : B) (F : w114334 ℤ f W) (F' : w114334 ℤ f' W') (δ : B → R)
    (w287526 w226659 : Fin g → 𝒟.w382262) (ϖ w778160 : σ → Fin g → 𝒟.w382262) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R (𝒟.v124024 n) ≤ r + 1 →
    w221475 p 𝒟.base 1 δ → 𝒟.w909234 p F δ w287526 ϖ → 𝒟.w909234 p F' δ w226659 w778160 →
    w221475 p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * MvPolynomial.eval₂ y (fun i => η (f i)) (μ.polynomial β γ w287526 ϖ) =
        y (𝒟.base W) ^ (p * g) *
          MvPolynomial.eval₂ y (fun i => η (f' i)) (μ.polynomial β γ w226659 w778160)

def w953246 : Prop := w155399 → v652689 → w204357 → w823876 → w954337

end w439130.w611278.v160468

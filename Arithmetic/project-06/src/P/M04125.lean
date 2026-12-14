import P.M24014
import P.M99756
import P.M80696
import P.M79584

noncomputable section
namespace w439130.w660845
open NumberField Polynomial IntermediateField Module w845435 D

def w052118 {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : Prop := ∀ j, A.coeff j ≠ 0 → (A.coeff j).natDegree + j ≤ e

def w895891 (G : MvPolynomial (Fin 2) w340002) {Ω : Type} [Field Ω] [Algebra w340002 Ω] (x y : Ω) : Prop :=
  Irreducible G ∧ Transcendental w340002 x ∧ w340002⟮x, y⟯ = ⊤ ∧ MvPolynomial.aeval ![x, y] G = 0

def w118774 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra w340002 Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    w895891 (MvPolynomial.map i G) x y →
    ∃ (M : v827334 K δ ((δ * finrank ℚ K + 2) ^ 20 * (H + 1))) (C : w569116 Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ (δ * finrank ℚ K + 2) ^ 20 * (H + 1) ∧ C.t = x - κ * y ∧
      M.w597018 i C (algebraMap w340002 Ω (i a₀) * y) ∧ w052118 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → v080867 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def v269328 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (g n : ℕ) (s : Ω) (S : Finset w340002),
  w541206 Ω g → {v : w877358 Ω | 1 < v.1 C.t}.encard = n → 2 < 2 * g + n → C.w332782 s →
  (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.v838020 ∧ ∃ l ≤ S.card * C.v838020, ∀ A B : w340002[X], B ≠ 0 →
      (Algebra.norm w340002⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → C.v838020 < B.natDegree

def w462383 : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* w340002) (Ω : Type) [Field Ω] [Algebra w340002 Ω]
  (C : w569116 Ω) (s : Ω) (a l : ℕ) (G : (w387038 K)[X]), 1 ≤ a → 2 ≤ C.v838020 → w042895 a C.v838020 G → w340002⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : w340002[X], B ≠ 0 → (Algebra.norm w340002⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.v838020 < B.natDegree) →
    v999155 a C.v838020 l (w308761 G) ∧ Irreducible ((w308761 G).map (mapRingHom (algebraMap K (AlgebraicClosure K)))) ∧
      v605318 (w308761 G) ≤ v152075 G ∧ ∀ t₀ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = w672347 (w308761 G) t₀ s₀

def w805393 : Prop :=
  w970938 → w768806 → w154517 → w118774 → v269328 → w462383 → v406768 → w137641

def w222550 : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), v686540 f δ H →
  w830753 (MvPolynomial.map (Int.castRingHom w340002) f) g n → 2 < 2 * g + n → ∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 →
    ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))
def w209181 : Prop := w137641 → w222550

def w876654 : Prop := ∀ G : MvPolynomial (Fin 2) w340002,
  (Irreducible G → (∃ a b : w340002, a ≠ 0 ∧ G = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨ ∃ g n, w830753 G g n) ∧
  ∀ g n, w830753 G g n → 1 ≤ n

def top {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (e + 1), monomial j ((A.coeff j).coeff (e - j))
def val {Ω : Type} [Field Ω] [Algebra w340002 Ω] (t y : Ω) (A : w340002[X][X]) : Ω :=
  A.eval₂ (eval₂RingHom (algebraMap w340002 Ω) t) y
def Flat {δ : ℕ} {Λ : ℝ} (M : v827334 ℚ δ Λ) : Prop := w052118 M.g M.g.natDegree ∧
  ((top M.g M.g.natDegree).map ((algebraMap ℚ w340002).comp (algebraMap (𝓞 ℚ) ℚ))).Separable
def w176860 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (o : w877358 Ω) (u : Ω) : Prop :=
  o.1 u = WithZero.exp (1 : ℤ) ∧ ∀ v : w877358 Ω, v ≠ o → v.1 u ≤ 1

def w541470 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : v827334 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω),
  M.w597018 (algebraMap ℚ w340002) C y → w052118 M.g M.g.natDegree →
    ∃ (M' : v827334 ℚ δ ((δ + 2) ^ 20 * (Λ + 1))) (C' : w569116 Ω) (b : ℕ), b ≤ 2 * δ ^ 3 ∧ C'.t = (C.t - b)⁻¹ ∧
      M'.w597018 (algebraMap ℚ w340002) C' (y * C'.t) ∧ Flat M'

def v862333 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : v827334 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω),
  M.w597018 (algebraMap ℚ w340002) C y → ∃ (r n : ℕ) (A : Fin r → (𝓞 ℚ)[X][X]), r ≤ (δ + 2) ^ 6 ∧ n ≤ (δ + 2) ^ 12 ∧
    let ev := v080867 ((algebraMap w340002 Ω).comp (algebraMap ℚ w340002)) C.t y
    (∀ ν, w845435.v686540 (A ν) ((δ + 2) ^ 20) ((δ + 2) ^ 30 * (Λ + 1)) ∧
      IsIntegral (Algebra.adjoin w340002 {C.t}) (ev (A ν) / ev (.C M.Δ) ^ n)) ∧
    ∀ w : Ω, IsIntegral (Algebra.adjoin w340002 {C.t}) w →
      ∃ (α : w340002[X][X]) (c : Fin r → w340002), w = val C.t y α + ∑ ν, c ν • (ev (A ν) / ev (.C M.Δ) ^ n)
def w976509 : Prop := w993289 → w626652 → w228358 → w970938 → w259900 → v862333

def w384643 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : v827334 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω),
  M.w597018 (algebraMap ℚ w340002) C y → Flat M → C.w166974 ∧ (∀ v : w877358 Ω, v.1 y ≤ max 1 (v.1 C.t)) ∧
    ∃ θ : w877358 Ω → w340002, Set.BijOn θ {v | 1 < v.1 C.t}
        {η | ((top M.g M.g.natDegree).map ((algebraMap ℚ w340002).comp (algebraMap (𝓞 ℚ) ℚ))).eval η = 0} ∧
      ∀ (A : w340002[X][X]) (e : ℕ), A.natDegree < M.g.natDegree →
        (w052118 A e ↔ ∀ v : w877358 Ω, 1 < v.1 C.t → v.1 (val C.t y A) ≤ WithZero.exp (e : ℤ)) ∧
        (w052118 A e → ∀ v : w877358 Ω, 1 < v.1 C.t →
          (v.1 (val C.t y A) < WithZero.exp (e : ℤ) ↔ (top A e).eval (θ v) = 0))

def w966555 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (o : w877358 Ω),
  (w541206 Ω 0 → ∃ u, w176860 o u) ∧ ∀ u, w176860 o u → w340002⟮u⟯ = ⊤ ∧
    ∃ Q : w340002[X], Q ≠ 0 ∧ Q.natDegree ≤ C.v838020 ∧ ∀ φ : Ω, (∀ v : w877358 Ω, v.1 φ ≤ max 1 (v.1 C.t)) →
      ∃ A : w340002[X], A.natDegree ≤ C.v838020 ∧ φ * aeval u Q = aeval u A

def w487116 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : v827334 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω)
  (y : Ω), M.w597018 (algebraMap ℚ w340002) C y → Flat M → w541206 Ω 0 →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* w340002) (A : (𝓞 E)[X][X]) (n : ℕ) (o : w877358 Ω),
      n ≤ (δ + 2) ^ 12 ∧ w845435.v686540 A ((δ + 2) ^ 40) ((δ + 2) ^ 100 * (Λ + 1)) ∧
      w176860 o (v080867 ((algebraMap w340002 Ω).comp i) C.t y A /
        v080867 ((algebraMap w340002 Ω).comp (algebraMap ℚ w340002)) C.t y (.C M.Δ) ^ n)
def w246553 : Prop := w993289 → v862333 → w384643 → w966555 → w199437 → w487116

def v384566 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (x y : Ω) (δ : ℕ) (L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* w340002) (A B Q : E[X]) (u : Ω), w340002⟮u⟯ = ⊤ ∧ Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, w351061.ht (P.coeff k) ≤ L) ∧
    x * aeval u (Q.map i) = aeval u (A.map i) ∧ y * aeval u (Q.map i) = aeval u (B.map i)

def w715326 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : v827334 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω)
  (y : Ω), M.w597018 (algebraMap ℚ w340002) C y → Flat M → w541206 Ω 0 → v384566 C.t y δ ((δ + 2) ^ 150 * (Λ + 1))
def w749723 : Prop := w487116 → w384643 → w966555 → w199437 → w715326

def w375939 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (Ω : Type) [Field Ω] [Algebra w340002 Ω] (x y : Ω),
  v686540 f δ H → w895891 (MvPolynomial.map (Int.castRingHom w340002) f) x y → w541206 Ω 0 →
    v384566 x y δ ((δ + 2) ^ 200 * (H + 1))
def w361477 : Prop := w118774 → w541470 → w715326 → w375939

end w439130.w660845

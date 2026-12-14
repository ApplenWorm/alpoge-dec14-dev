import P.M10993
import P.M97649

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

structure w569116 (Ω : Type) [Field Ω] [Algebra w340002 Ω] where
  t : Ω
  transcendental : Transcendental w340002 t
  finite : FiniteDimensional w340002⟮t⟯ Ω
  d : Derivation w340002 Ω Ω
  w503969 : d t = 1

namespace w569116
variable {Ω : Type} [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω)

def v838020 : ℕ := finrank w340002⟮C.t⟯ Ω
def Over (v : w877358 Ω) (b : w340002) (e : ℕ) : Prop :=
  0 < e ∧ v.1 (C.t - algebraMap w340002 Ω b) = exp (-e : ℤ)
def w166974 : Prop := ∀ v : w877358 Ω, 1 < v.1 C.t → v.1 C.t = exp (1 : ℤ)
def w332782 (s : Ω) : Prop := IsIntegral (Algebra.adjoin w340002 {C.t}) s ∧ w340002⟮C.t, s⟯ = ⊤ ∧
  ∀ v b e, C.Over v b e → 2 ≤ e → v.1 (C.d s) = exp (e - 1 : ℤ)
def v407508 (ρ : Ω) (N M : ℕ) (w : Ω) : Ω :=
  ((List.range N).flatMap fun e => (List.range M).map fun i => (e + 1, M - i)).foldl
    (fun u (p : ℕ × ℕ) => p.1 * ρ * C.d u + p.2 * C.d ρ * u) w
end w569116

section Model
variable {K : Type} [Field K] [NumberField K]

def v686540 (P : (𝓞 K)[X][X]) (n : ℕ) (Λ : ℝ) : Prop :=
  P.natDegree ≤ n ∧ ∀ i, (P.coeff i).natDegree ≤ n ∧
  ∀ j, Real.log (max 1 (house (((P.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ

def v080867 {L : Type} [Field L] (φ : K →+* L) (t y : L) (P : (𝓞 K)[X][X]) : L :=
  P.eval₂ (eval₂RingHom (φ.comp (algebraMap (𝓞 K) K)) t) y

variable (K) in
structure v827334 (δ : ℕ) (Λ : ℝ) where
  g : (𝓞 K)[X][X]
  B : (𝓞 K)[X][X]
  Δ : (𝓞 K)[X]
  R : (𝓞 K)[X]
  monic : g.Monic
  degree : g.natDegree ≤ δ
  weight : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)
  w096180 : g ∣ B * derivative g - C Δ
  ne_zero : Δ ≠ 0
  separable : (R.map (algebraMap (𝓞 K) K)).Separable
  zeros : ∃ n, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ n
  sized : v686540 g (2 * δ ^ 3) Λ ∧ v686540 B (2 * δ ^ 3) Λ ∧ v686540 (C Δ) (2 * δ ^ 3) Λ ∧
      v686540 (C R) (2 * δ ^ 3) Λ

def v827334.w597018 {δ : ℕ} {Λ : ℝ} (M : v827334 K δ Λ) (i : K →+* w340002) {Ω : Type} [Field Ω]
    [Algebra w340002 Ω] (C : w569116 Ω)
    (y : Ω) : Prop :=
  v080867 ((algebraMap w340002 Ω).comp i) C.t y M.g = 0 ∧ w340002⟮C.t, y⟯ = ⊤ ∧ C.v838020 = M.g.natDegree
end Model

def w993289 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω),
  (∀ v : w877358 Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧ (∀ v b e, C.Over v b e → e ≤ C.v838020) ∧
  (∀ b, {v | ∃ e, C.Over v b e}.encard ≤ C.v838020) ∧
  ∀ w : Ω, (∀ v : w877358 Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin w340002 {C.t}) w

def w626652 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (v : w877358 Ω)
    (b : w340002) (e : ℕ) (j : ℤ)
  (w : Ω), C.Over v b e → v.1 w = exp (-j) → v.1
      (e * (C.t - algebraMap w340002 Ω b) * C.d w - j * w) < v.1 w

def w228358 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (v : w877358 Ω) (b : w340002)
    (e N M : ℕ)
  (R : w340002[X]) (w : Ω), C.Over v b e → e ≤ N → R.eval b = 0 → (derivative R).eval b ≠ 0 →
    (v.1 w ≤ exp (M : ℤ) → v.1 (C.v407508 (aeval C.t R) N M w) ≤ 1) ∧
    (v.1 w ≤ 1 → v.1 (C.v407508 (aeval C.t R) N M w) = v.1 w)
def w309656 : Prop := w626652 → w228358

def w970938 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : v827334 K δ Λ)
    (i : K →+* w340002)
  (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω) (v : w877358 Ω) (b : w340002) (e : ℕ),
      M.w597018 i C y →
    C.Over v b e → 2 ≤ e → v080867 i b 0 (.C M.Δ) = 0 ∧ ∃ c : Fin (2 * δ ^ 3 + 1) × Fin δ → w340002,
      v.1 ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / v080867 ((algebraMap w340002 Ω).comp i) C.t y
          (.C M.Δ)) = exp (-1 : ℤ)

def v269328 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (g : ℕ) (s : Ω)
    (S : Finset w340002), 2 ≤ g →
  w541206 Ω g → C.w166974 → C.w332782 s → (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.v838020 ∧ ∃ l ≤ S.card * C.v838020, ∀ A B : w340002[X], B ≠ 0 →
      (Algebra.norm w340002⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
          2 * C.v838020 < B.natDegree

def w462383 : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* w340002) (Ω : Type) [Field Ω]
    [Algebra w340002 Ω]
  (C : w569116 Ω) (s : Ω) (a l : ℕ) (G : (w387038 K)[X]), 1 ≤ a → 2 ≤ C.v838020 → w042895 a C.v838020 G →
      w340002⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : w340002[X], B ≠ 0 → (Algebra.norm w340002⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B =
        aeval C.t A →
      2 * C.v838020 < B.natDegree) →
    v999155 a C.v838020 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))

def w016441 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → w650212 (MvPolynomial.map i G) → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    ∃ (M : v827334 K δ ((δ * finrank ℚ K + 2) ^ 14 * (H + 1))) (Ω : Type) (_ : Field Ω)
        (_ : Algebra w340002 Ω) (C : w569116 Ω)
      (y : Ω) (g : ℕ), M.w597018 i C y ∧ C.w166974 ∧ 2 ≤ g ∧ w541206 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, w351061.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, v080867 (RingHom.id K) t₀ y₀ M.g = 0 ∧ w351061.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + w351061.ht t₀)

def w259900 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ L : ℝ) (M : v827334 K δ Λ)
    (i : K →+* w340002)
  (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω) (A : (𝓞 K)[X][X]), M.w597018 i C y →
    v686540 A (2 * δ ^ 3) L → ∃ A' : (𝓞 K)[X][X], v686540 A' (14 * δ ^ 8) (L + (δ + 2) ^ 10 * (Λ + 1)) ∧
      let ev := v080867 ((algebraMap w340002 Ω).comp i) C.t y
      C.v407508 (ev (.C M.R)) δ (2 * δ ^ 4) (ev A / ev (.C M.Δ)) =
          ev A' / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1)

def w768806 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ) (Λ : ℝ) (M : v827334 K δ Λ)
    (i : K →+* w340002)
  (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω), M.w597018 i C y →
    ∃ A : (𝓞 K)[X][X], v686540 A (14 * δ ^ 8) ((δ + 2) ^ 12 * (Λ + 1)) ∧
      let ev := v080867 ((algebraMap w340002 Ω).comp i) C.t y
      C.w332782 (ev A / ev (.C M.Δ) ^ (2 * δ ^ 5 + 1))
def w002584 : Prop := w993289 → w626652 → w228358 → w970938 → w259900 →
    w768806

def w154517 : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ m n : ℕ) (Λ L : ℝ)
    (M : v827334 K δ Λ)
  (i : K →+* w340002) (Ω : Type) [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω) (A : (𝓞 K)[X][X]),
      M.w597018 i C y →
    v686540 A m L → n ≤ m →
    let ev := v080867 ((algebraMap w340002 Ω).comp i) C.t y
    IsIntegral (Algebra.adjoin w340002 {C.t}) (ev A / ev (.C M.Δ) ^ n) →
    ∃ G : (w387038 K)[X], w042895 (2 * δ * m) C.v838020 G ∧ v152075 G ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) ∧
      G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap w340002 Ω).comp i) ![1, C.t])
          (ev A / ev (.C M.Δ) ^ n) = 0 ∧
      ∀ t₀ y₀ : K, v080867 (RingHom.id K) t₀ y₀ M.g = 0 →
        w351061.ht t₀ ≤ Λ + 1 ∨ ∃ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = 0

def w632277 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002)
    (G : MvPolynomial (Fin 2) K)
  (H : ℝ), G.totalDegree ≤ δ → w650212 (MvPolynomial.map i G) → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (w387038 K)[X]) (α β : K) (lam : w387038 K), v999155 (28 * δ ^ 9) N G' α β lam ∧
      v152075 G' + w351061.ht α + w351061.ht β + v088786 lam ≤ (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, w351061.ht (P j) ≤
          (δ * finrank ℚ K + 2) ^ 200 * (H + 1) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ w351061.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + w351061.ht t)
def w809937 : Prop :=
  w016441 → w970938 → w768806 → w154517 → v269328 → w462383 → w632277

end w403962.w578840

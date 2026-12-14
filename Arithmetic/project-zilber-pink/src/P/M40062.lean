import P.M96925
import P.M24014
import P.M88203

noncomputable section
namespace w439130.w906888
open NumberField Polynomial Module w357961 w439130.D v896959
open w357961.w080701 (w702044)

def w255201 {F : Type} [Field F] [NumberField F] (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : ℝ :=
  v152075 G + w351061.ht α + w351061.ht β + v088786 lam

def w256785 (a N B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 → w351061.ht t ≤ B * w255201 G α β lam + v088870 B F

def w455397 (B : ℕ → ℕ → ℕ) : Prop := ∀ a N, w256785 a N (B a N)

def w917941 (B : ℕ → ℕ) : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w845435.w340002) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → w845435.w650212 (MvPolynomial.map i G) → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, w351061.ht (P j) ≤ B δ * H + v088870 (B δ) K

section Integral
variable {F : Type} [Field F] [NumberField F] (a N : ℕ) (Λ : ℝ) (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
structure w001274 : Prop where
  nonneg : 0 ≤ Λ
  form : w977590 a N G
  size : ∀ i m, w168457 ((G.coeff i).coeff m) ≤ Λ
  lead : MvPolynomial.eval ![0, 1] (v163401 (w569867 G) (derivative (w569867 G))) ≠ 0
structure w913361 (α β : 𝓞 F) (lam : MvPolynomial (Fin 2) (𝓞 F)) : Prop extends w001274 a N Λ G where
  data : v999155 a N (w569867 G) (α : F) (β : F) (lam.map (algebraMap (𝓞 F) F))
  small : w168457 α ≤ Λ ∧ w168457 β ≤ Λ ∧ ∀ m, w168457 (lam.coeff m) ≤ Λ
structure w980936 (h : ℝ) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) : Prop where
  rel : ∀ i, (w687699 G m₀ i).totalDegree ≤ w117922 a N ∧ (∀ m, w168457 ((w687699 G m₀ i).coeff m) ≤ Λ) ∧
    MvPolynomial.eval z (w687699 G m₀ i) = 0
  w373745 : w168457 m₀ ≤ Λ
  size : ∀ l, w168457 (z l) ≤ wt a l * (h + Λ)
  norm : h - Λ ≤ w370835 (z 0)
  ne : m₀ ≠ 0 ∧ z 0 ≠ 0
  off : MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (v163401 (w569867 G) (derivative (w569867 G))) ≠ 0
end Integral

def w735129 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) (Λ : ℝ), v999155 a N G α β lam →
    Λ = c a N * (w255201 G α β lam + w697787 F) → ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    w351061.ht t ≤ Λ ∨ ∃ (G' : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α' β' : 𝓞 F) (w952561 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      w913361 a N Λ G' α' β' w952561 ∧
      MvPolynomial.eval ![1, t'] (v163401 (w569867 G') (derivative (w569867 G'))) ≠ 0 ∧
      (w569867 G').eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧ w351061.ht t ≤ w351061.ht t' + Λ ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def w478571 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s t : F) (Λ : ℝ), 1 ≤ a → 2 ≤ N →
    w001274 a N Λ G → MvPolynomial.eval ![1, t] (v163401 (w569867 G) (derivative (w569867 G))) ≠ 0 →
    (w569867 G).eval₂ (MvPolynomial.eval ![1, t]) s = 0 → (∀ w : InfinitePlace F, w t ≤ 2) →
    ∃ m₀ z, w980936 a N (c a N * (Λ + w697787 F)) G (w351061.ht t) m₀ z

def w906770 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l → (∀ i j, w168457 (A i j) ≤ l) →
    ∃ E : 𝓞 F, E ≠ 0 ∧ w168457 E ≤ (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 → (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def w223896 (c : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → ∀ (p : ℕ) [Fact p.Prime], (w387038 (w702044 p))[X] → w702044 p → w702044 p → w387038 (w702044 p) → Prop) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α β : 𝓞 F)
    (lam : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), w913361 a N Λ G α β lam →
    ∃ E : 𝓞 F, E ≠ 0 ∧ w168457 E ≤ c a N * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* v608917 p), IsUnit (σ E) → w117922 a N < p →
      Q a N p (w200149 σ G) (w933866 (σ α)) (w933866 (σ β)) (lam.map (w933866.comp σ))

def w883033 (c : ℕ → ℕ → ℕ) : Prop := w223896 c fun _ _ _ _ G _ _ _ => Irreducible G
def w870470 (c : ℕ → ℕ → ℕ) : Prop := w223896 c fun a N _ _ G α β lam =>
  ∀ h, h ∣ v163401 G (derivative G) → h ∣ v163401 G (w900527 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)
def w340834 (c : ℕ → ℕ → ℕ) : Prop := w223896 c fun a N _ _ G α β lam => w290340 a N G α β lam

def w669113 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ h : ℝ) (m₀ : 𝓞 F)
    (z : Fin 5 → 𝓞 F), w001274 a N Λ G → w980936 a N Λ G h m₀ z →
    ∃ E : 𝓞 F, E ≠ 0 ∧ w168457 E ≤ c a N * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* v608917 p), IsUnit (σ E) → w977590 a N (G.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (v163401 (w200149 σ G) (derivative (w200149 σ G))) ≠ 0 ∧
        MvPolynomial.eval ![w933866 (σ (z 0)), w933866 (σ (z 2))] (v163401 (w200149 σ G) (derivative (w200149 σ G))) ≠ 0 ∧
        w933866 (σ (z 0)) ≠ 0 ∧ w933866 (σ m₀) ≠ 0

def w700668 : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w845435.w340002) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → w845435.w650212 (MvPolynomial.map i G) → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    ∃ (M : w845435.v827334 K δ ((δ + 2) ^ 16 * (H + w697787 K))) (Ω : Type) (_ : Field Ω) (_ : Algebra w845435.w340002 Ω)
      (C : w845435.w569116 Ω) (y : Ω) (g : ℕ), M.w597018 i C y ∧ C.w166974 ∧ 2 ≤ g ∧ w845435.w541206 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, w351061.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, w845435.v080867 (RingHom.id K) t₀ y₀ M.g = 0 ∧ w351061.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + w351061.ht t₀)

def w662560 : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w845435.w340002) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → w845435.w650212 (MvPolynomial.map i G) → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (w387038 K)[X]) (α β : K) (lam : w387038 K), v999155 (28 * δ ^ 9) N G' α β lam ∧
      w255201 G' α β lam ≤ (δ + 2) ^ 210 * (H + w697787 K) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, w351061.ht (P j) ≤ (δ + 2) ^ 210 * (H + w697787 K) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ w351061.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + w351061.ht t)
end w439130.w906888

namespace w439130.w906888
open w439130.D
def w305037 (cm w729349 cd cp : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  8 * w117922 a N * (cm a N + 1) * (w729349 a N + 1) * (cd a N + cp a N + 1) * (B (w117922 a N) + 1)
def w975576 (B : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ := 4 * (δ + 2) ^ 216 * (∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N + 1)

def w498341 : Prop := ∀ ci cg, w883033 ci → w870470 cg → w340834 fun a N => ci a N + cg a N
def w612127 : Prop := ∀ cm w729349 cd cp B, w249830 → w735129 cm → w478571 w729349 → w340834 cd →
  w669113 cp → w703221 → w984917 B → w455397 (w305037 cm w729349 cd cp B)
def w074908 : Prop := ∀ B, w593466 → w455397 B →
  w151421 fun a N _ => 9 * B a N * (B a N).factorial
def w509947 : Prop := w700668 → w845435.w970938 → w845435.w768806 →
  w845435.w154517 → w845435.v269328 → w845435.w462383 → w662560
def w549557 : Prop := ∀ B, w249830 → w662560 → w455397 B → w917941 (w975576 B)
end w439130.w906888

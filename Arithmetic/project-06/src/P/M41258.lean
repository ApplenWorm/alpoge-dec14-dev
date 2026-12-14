import P.M37040
import P.M04125
import P.M65108

noncomputable section
namespace w439130.w660845.w517469
open NumberField Polynomial w357961 IsDedekindDomain Module
open w357961.w080701 (w702044)
open D (w672347)
open v896959 (w168457)
open w906888 (w697787 w370835 w509073)
open w845435 (w340002 w569116 v080867)

def w043293 {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def v827334 : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  v999155 a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → w672347 G t s = 0 →
  ∃ (w452882 : (𝓞 F)[X][X]) (j : ℕ) (s' : F), v088177 a N w452882 ∧ v999155 a N 0 (up w452882) ∧
    Irreducible ((up w452882).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    w488775 w452882 (v929462 a N 1 ^ 3 * (v605318 G + Real.log (l + 1) + w697787 F)) ∧
    w672347 (up w452882) (t + j) s' = 0 ∧ j ≤ finrank ℚ F ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def w673210 : Prop := ∀ (m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  w697787 F + w043293 S ≤ Y →
  ∃ x w u1 w780697 m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + w780697 * w ∧
    w168457 x ≤ w351061.ht t + 10 * m * Y ∧ m * w168457 w ≤ w351061.ht t + 10 * m * Y ∧ w168457 u1 ≤ w351061.ht t + 10 * m * Y ∧
    w168457 w780697 ≤ w351061.ht t + 10 * m * Y ∧ w168457 m0 ≤ 10 * m * Y ∧ w351061.ht t - 1 ≤ w370835 x

def w455637 : Prop := ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, w168457 (A.coeff j) ≤ L) → (∀ j, w168457 (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ w168457 E ≤ 50 * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def w647871 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (w452882 : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → v088177 a N w452882 → w488775 w452882 Λ →
  Irreducible ((up w452882).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ w168457 E ≤ v929462 a N 1 ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* w702044 p),
    φ E ≠ 0 → N < p → Irreducible (w452882.map (mapRingHom φ))

def w966096 : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (w452882 : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), v088177 a N w452882 → v999155 a N l (up w452882) →
  Irreducible ((up w452882).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → w488775 w452882 Λ → Real.log (l + 1) ≤ Λ →
  w168457 m0 ≤ Λ → w168457 (z 0) ≤ L → 2 * N * w168457 (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (w225675 (up w452882) (derivative (up w452882))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (w687699 a N w452882 m0 q) = 0) →
  ∃ M : 𝓞 F, M ≠ 0 ∧ w168457 M ≤ v929462 a N 1 ^ 12 * (1 + Λ) + v929462 a N 1 * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), IsUnit (σ M) → N < p →
      w767388 a N l p (w452882.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def v406768 : Prop := ∀ (a N l Q : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F) (T : ℝ), 0 ≤ T →
    (∀ J, T ≤ J → w509073 F (Fin 5) (Fin 2) 2 1 (w117922 a N) Q J) → v999155 a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → w672347 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    w351061.ht t ≤ v929462 a N 1 ^ 18 * (Q + 1) * (v605318 G + Real.log (l + 1) + w697787 F + w043293 S) + T

def w118774 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra w340002 Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    w895891 (MvPolynomial.map i G) x y →
    ∃ (M : w845435.v827334 K δ ((δ + 2) ^ 22 * (H + w697787 K))) (C : w569116 Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧
      a₀ ≠ 0 ∧ w168457 a₀ ≤ (δ + 2) ^ 22 * (H + w697787 K) ∧ C.t = x - κ * y ∧
      M.w597018 i C (algebraMap w340002 Ω (i a₀) * y) ∧ w052118 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → v080867 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def w805393 : Prop := w845435.w970938 → w845435.w768806 → w845435.w154517 → w118774 →
  v269328 → w462383 → v406768 → w091420 → w137641

end w439130.w660845.w517469

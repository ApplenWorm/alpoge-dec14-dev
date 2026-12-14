import P.M79584

noncomputable section
namespace w439130.w660845
open NumberField Polynomial w357961 w357961.w560388.w846893 IsDedekindDomain
open w357961.w080701 (w702044)
open D (w184290 w933866 w040448 w672347)
open v896959 (w168457)

def v929462 (a N d : ℕ) : ℝ := 30 * a * N ^ 2 * d

section
variable {F : Type} [Field F] [NumberField F]
def w488775 (G : (𝓞 F)[X][X]) (Λ : ℝ) : Prop := ∀ i j, w168457 ((G.coeff i).coeff j) ≤ Λ
abbrev up (G : (𝓞 F)[X][X]) : F[X][X] := G.map (mapRingHom (algebraMap (𝓞 F) F))
end

def v827334 : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  Module.finrank ℚ F = d → v999155 a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  w672347 G t s = 0 →
  ∃ (w452882 : (𝓞 F)[X][X]) (l' j : ℕ) (s' : F), v088177 a N w452882 ∧ v999155 a N l' (up w452882) ∧
    Irreducible ((up w452882).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    w488775 w452882 (v929462 a N d ^ 3 * (1 + v605318 G)) ∧ Real.log (l' + 1) ≤ Real.log (l + 1) + v929462 a N d * (1 + v605318 G) ∧
    w672347 (up w452882) (t + j) s' = 0 ∧ j ≤ d ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def w673210 : Prop := ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), Module.finrank ℚ F = d → 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Y →
  ∃ x w u1 w780697 m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + w780697 * w ∧
    w168457 x ≤ w351061.ht t + (10 * m * d) ^ 3 * Y ∧ m * w168457 w ≤ w351061.ht t + (10 * m * d) ^ 3 * Y ∧
    w168457 u1 ≤ w351061.ht t + (10 * m * d) ^ 3 * Y ∧ w168457 w780697 ≤ w351061.ht t + (10 * m * d) ^ 3 * Y ∧
    w168457 m0 ≤ (10 * m * d) ^ 3 * Y ∧ d * (w351061.ht t - 1) ≤ v023688 (Algebra.norm ℤ x)

def w886722 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (w452882 : (𝓞 F)[X][X]) (s t : F)
  (x w u1 w780697 m0 : 𝓞 F) (Λ L : ℝ), 1 ≤ a → 2 ≤ N → v088177 a N w452882 → w488775 w452882 Λ → w672347 (up w452882) t s = 0 →
  (x : F) = t * (w : F) ^ (2 * N) → m0 = u1 * x + w780697 * w → w168457 x ≤ L → 2 * N * w168457 w ≤ L → w168457 m0 ≤ Λ →
  ∃ y : 𝓞 F, w168457 y ≤ a * L + Λ + v929462 a N 1 ∧ ∀ q, (w687699 a N w452882 m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧
    (∀ μ, w168457 ((w687699 a N w452882 m0 q).coeff μ) ≤ Λ + v929462 a N 1) ∧
    MvPolynomial.eval ![x, y, w, u1, w780697] (w687699 a N w452882 m0 q) = 0

def w087107 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (w452882 H : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → v088177 a N w452882 → H.natDegree ≤ N → (∀ i, (H.coeff i).natDegree ≤ a * (N - i)) → w488775 w452882 Λ → w488775 H Λ →
  (w225675 w452882 H).natDegree ≤ a * N ^ 2 ∧ ∀ j, w168457 ((w225675 w452882 H).coeff j) ≤ v929462 a N 1 ^ 4 * (1 + Λ)

def w210951 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (A : (𝓞 F)[X]) (t : F) (L : ℝ), A ≠ 0 →
  A.natDegree ≤ n → (∀ j, w168457 (A.coeff j) ≤ L) → (A.map (algebraMap (𝓞 F) F)).eval t = 0 →
  w351061.ht t ≤ 2 * (n + 1) * (1 + L)

def w455637 : Prop := ∀ (n N d : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  Module.finrank ℚ F = d → A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, w168457 (A.coeff j) ≤ L) →
  (∀ j, w168457 (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : ℤ, E ≠ 0 ∧ v023688 E ≤ 50 * d * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def w647871 : Prop := ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F] (w452882 : (𝓞 F)[X][X]) (Λ : ℝ),
  Module.finrank ℚ F = d → 1 ≤ a → 2 ≤ N → v088177 a N w452882 → w488775 w452882 Λ →
  Irreducible ((up w452882).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : ℤ, E ≠ 0 ∧ v023688 E ≤ v929462 a N d ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* w702044 p),
    ¬ (p : ℤ) ∣ E → N < p → Irreducible (w452882.map (mapRingHom φ))

def w966096 : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (w452882 : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), Module.finrank ℚ F = d → v088177 a N w452882 → v999155 a N l (up w452882) →
  Irreducible ((up w452882).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → w488775 w452882 Λ → Real.log (l + 1) ≤ Λ →
  w168457 m0 ≤ Λ → w168457 (z 0) ≤ L → 2 * N * w168457 (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (w225675 (up w452882) (derivative (up w452882))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (w687699 a N w452882 m0 q) = 0) →
  ∃ M : ℤ, M ≠ 0 ∧ v023688 M ≤ v929462 a N d ^ 12 * (1 + Λ) + v929462 a N d * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ M → N < p →
      w767388 a N l p (w452882.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def w765238 : Prop := ∀ (a N : ℕ) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G : R[X][X]) (m0 : R)
  (q : Fin 2), w687699 a N (G.map (mapRingHom φ)) (φ m0) q = MvPolynomial.map φ (w687699 a N G m0 q)

def w437650 : Prop := w087107 → w455637 → w647871 → w765238 → w966096

end w439130.w660845

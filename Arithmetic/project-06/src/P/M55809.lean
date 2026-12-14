import P.M40876
import P.M23309

noncomputable section
namespace w439130.D
open NumberField Polynomial w357961 w357961.w560388.w846893
open w357961.w080701 (w702044)

section
variable {R : Type} [CommRing R]
def w118198 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def w687699 (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![w118198 G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure w977590 {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure w290340 {K : Type} [Field K] (a N : ℕ) (G : (w387038 K)[X]) (α β : K) (lam : w387038 K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : w042895 a N G
  w605702 : lam.IsHomogeneous (a - 1)
  w403806 : Irreducible G
  R : ∀ h : w387038 K, h ∣ v163401 G (derivative G) → h ∣ v163401 G (w900527 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def w355979 (a N : ℕ) : ℕ := 8 * a * N ^ 2
def v989661 (a N : ℕ) : ℕ := w355979 a N * (a * N + 2) + 2 * a * (N - 1)
def w117922 (a N : ℕ) : ℕ := v989661 a N + 100 * a ^ 2 * N ^ 4 + 5
def w040448 (a N d : ℕ) : ℕ := 2 * (d + 1) * w117922 a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
abbrev w184290 : Fin 5 → ℕ := fun _ => 2
def w933866 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

def w703221 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], w117922 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (w702044 p)))[X]) (m0 : WittVector p (w702044 p)) (ζ : Fin 5 → WittVector p (w702044 p))
    (α β : w702044 p) (lam : w387038 (w702044 p)), w977590 a N G →
    w290340 a N (G.map (MvPolynomial.map w933866)) α β lam →
    MvPolynomial.eval ![0, 1] (v163401 (G.map (MvPolynomial.map w933866)) (derivative (G.map (MvPolynomial.map w933866)))) ≠ 0 →
    MvPolynomial.eval ![w933866 (ζ 0), w933866 (ζ 2)]
      (v163401 (G.map (MvPolynomial.map w933866)) (derivative (G.map (MvPolynomial.map w933866)))) ≠ 0 →
    w933866 (ζ 0) ≠ 0 → w933866 m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (w687699 G m0 q) = 0) →
    ∃ P : v129527 (w702044 p) w184290, P ∈ w271546 p w184290 (w702044 p) 1 (w117922 a N) ∧ P ∈ w271546 p w184290 (w702044 p) (wt a) (v989661 a N) ∧
      P ∈ (Submodule.span (w702044 p) {w199037 p w184290 (w702044 p) (MvPolynomial.X 0) ^ (v989661 a N + 1)} ⊔
          w783971 p (w702044 p) 2 (w117922 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w317477 p w184290 (w702044 p)) (w687699 G m0 q))) *
        w271546 p w184290 (w702044 p) 1 (w117922 a N) ∧
      ev (w702044 p) w184290 ζ P ≠ 0

def w376296 : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (w702044 p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (w796490 : ℝ), 0 ≤ w796490 → 2 * d * w117922 a N ≤ k →
    (∀ i, ∃ P : v129527 (w702044 p) w184290, P ∈ w271546 p w184290 (w702044 p) 1 (w117922 a N) ∧ P ∈ w271546 p w184290 (w702044 p) (wt a) (v989661 a N) ∧
      P ∈ (Submodule.span (w702044 p) {w199037 p w184290 (w702044 p) (MvPolynomial.X 0) ^ (v989661 a N + 1)} ⊔
          w783971 p (w702044 p) 2 (w117922 a N) (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w317477 p w184290 (w702044 p))
            (w687699 (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        w271546 p w184290 (w702044 p) 1 (w117922 a N) ∧
      ev (w702044 p) w184290 (fun l => σ i (z l)) P ≠ 0) →
    ∃ w161820 ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (w702044 p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => w317477 p (fun _ : Fin 5 × Fin d => 2) (w702044 p) (l, q.2)) (w687699 G m0 q.1))
        (fun q => (fun l => w796490 * wt a l) q.1) (fun _ => d * v989661 a N * w796490)
        (fun j _ => (∏ i, w199037 p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^ (fun _ : ℕ => v989661 a N + 1) j) 1,
      ev (w702044 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) w161820 ≠ 0

def w448908 (w930378 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((w930378 a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + v152075 G + w351061.ht α + w351061.ht β + v088786 lam + Real.log |(discr F : ℝ)|) < w351061.ht t →
    ∃ (J : ℝ) (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (w796490 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ w796490 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ w796490 * wt a l * J ∧ w796490 * wt a l ≤ 1 / 5) ∧
      (∀ i, (w687699 w452882 m0 i).totalDegree ≤ w040448 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((w687699 w452882 m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (w687699 w452882 m0 i) = 0) ∧
      v023688 (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * v989661 a N * w796490 : ℝ) + 1 / w040448 a N d ≤ (v989661 a N + 1 : ℕ) * (v023688 (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ v023688 M ≤ w040448 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ M → w040448 a N d < p →
        ∃ (α' β' : w702044 p) (w952561 : w387038 (w702044 p)), w977590 a N (w452882.map (MvPolynomial.map σ)) ∧
          w290340 a N ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866)) α' β' w952561 ∧
          MvPolynomial.eval ![0, 1] (v163401 ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866))
            (derivative ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866)))) ≠ 0 ∧
          MvPolynomial.eval ![w933866 (σ (z 0)), w933866 (σ (z 2))]
            (v163401 ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866))
              (derivative ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866)))) ≠ 0 ∧
          w933866 (σ (z 0)) ≠ 0 ∧ w933866 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (w687699 (w452882.map (MvPolynomial.map σ)) (σ m0) q) = 0

end w439130.D

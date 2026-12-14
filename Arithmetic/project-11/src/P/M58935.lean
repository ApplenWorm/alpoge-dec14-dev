import P.M13756
import P.M58801
import P.M40876
import P.M56484
import P.M71008
import P.M52671

noncomputable section
namespace w403962.w897473
open NumberField Polynomial w357961 w439130.D w357961.w560388.w846893
open w357961.w080701 (w702044)

section
variable {R : Type} [CommRing R]

def w263850 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)

def w611698 (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![w263850 G,
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]

end

structure w603371 {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) :
    Prop where
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  w607557 : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure w037869 {K : Type} [Field K] (a N : ℕ) (G : (w387038 K)[X]) (α β : K)
    (lam : w387038 K) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  w981559 : w042895 a N G
  w486456 : lam.IsHomogeneous (a - 1)
  irreducible : Irreducible G
  w852237 : ∀ h : w387038 K, h ∣ v163401 G (derivative G) →
    h ∣ v163401 G (w900527 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def w127343 (a N : ℕ) : ℕ := 8 * a * N ^ 2

def w687239 (a N : ℕ) : ℕ := w127343 a N * (a * N + 2) + 2 * a * (N - 1)

def w427858 (a N : ℕ) : ℕ := w687239 a N + 100 * a ^ 2 * N ^ 4 + 5

def w231904 (a N d : ℕ) : ℕ := 2 * (d + 1) * w427858 a N

def w303618 (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]

abbrev w501759 : Fin 5 → ℕ := fun _ => 2

def w186276 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

def w331805 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], w427858 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (w702044 p)))[X]) (m0 : WittVector p (w702044 p))
    (ζ : Fin 5 → WittVector p (w702044 p)) (α β : w702044 p) (lam : w387038 (w702044 p)),
    w603371 a N G →
    w037869 a N (G.map (MvPolynomial.map w186276)) α β lam →
    MvPolynomial.eval ![0, 1] (v163401 (G.map (MvPolynomial.map w186276))
      (derivative (G.map (MvPolynomial.map w186276)))) ≠ 0 →
    MvPolynomial.eval ![w186276 (ζ 0), w186276 (ζ 2)]
      (v163401 (G.map (MvPolynomial.map w186276))
        (derivative (G.map (MvPolynomial.map w186276)))) ≠ 0 →
    w186276 (ζ 0) ≠ 0 → w186276 m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (w611698 G m0 q) = 0) →
    ∃ P : v129527 (w702044 p) w501759, P ∈ w271546 p w501759 (w702044 p) 1 (w427858 a N) ∧
      P ∈ w271546 p w501759 (w702044 p) (w303618 a) (w687239 a N) ∧
      P ∈ (Submodule.span (w702044 p)
            {w199037 p w501759 (w702044 p) (MvPolynomial.X 0) ^ (w687239 a N + 1)} ⊔
          w439130.w783971 p (w702044 p) 2 (w427858 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w317477 p w501759 (w702044 p))
              (w611698 G m0 q))) *
        w271546 p w501759 (w702044 p) 1 (w427858 a N) ∧
      ev (w702044 p) w501759 ζ P ≠ 0

def w502628 : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (w702044 p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (w796490 : ℝ), 0 ≤ w796490 →
    2 * d * w427858 a N ≤ k →
    (∀ i, ∃ P : v129527 (w702044 p) w501759, P ∈ w271546 p w501759 (w702044 p) 1 (w427858 a N) ∧
      P ∈ w271546 p w501759 (w702044 p) (w303618 a) (w687239 a N) ∧
      P ∈ (Submodule.span (w702044 p)
            {w199037 p w501759 (w702044 p) (MvPolynomial.X 0) ^ (w687239 a N + 1)} ⊔
          w439130.w783971 p (w702044 p) 2 (w427858 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w317477 p w501759 (w702044 p))
              (w611698 (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        w271546 p w501759 (w702044 p) 1 (w427858 a N) ∧
      ev (w702044 p) w501759 (fun l => σ i (z l)) P ≠ 0) →
    ∃ w161820 ∈ w439130.null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (w702044 p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => w317477 p (fun _ : Fin 5 × Fin d => 2) (w702044 p) (l, q.2)) (w611698 G m0 q.1))
        (fun q => (fun l => w796490 * w303618 a l) q.1) (fun _ => d * w687239 a N * w796490)
        (fun j _ => (∏ i, w199037 p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^
          (fun _ : ℕ => w687239 a N + 1) j) 1,
      ev (w702044 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) w161820 ≠ 0

def w060578 (w930378 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((w930378 a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + v152075 G + w351061.ht α + w351061.ht β + v088786 lam +
          Real.log |(discr F : ℝ)|) < w351061.ht t →
    ∃ (J : ℝ) (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (w796490 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ w796490 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ w796490 * w303618 a l * J ∧
        w796490 * w303618 a l ≤ 1 / 5) ∧
      (∀ i, (w611698 w452882 m0 i).totalDegree ≤ w231904 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((w611698 w452882 m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (w611698 w452882 m0 i) = 0) ∧
      w439130.v023688 (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * w687239 a N * w796490 : ℝ) + 1 / w231904 a N d ≤
        (w687239 a N + 1 : ℕ) * (w439130.v023688 (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ w439130.v023688 M ≤ w231904 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ M →
        w231904 a N d < p →
        ∃ (α' β' : w702044 p) (w952561 : w387038 (w702044 p)),
          w603371 a N (w452882.map (MvPolynomial.map σ)) ∧
          w037869 a N ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w186276))
            α' β' w952561 ∧
          MvPolynomial.eval ![0, 1]
            (v163401 ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w186276))
              (derivative ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w186276))))
                ≠ 0 ∧
          MvPolynomial.eval ![w186276 (σ (z 0)), w186276 (σ (z 2))]
            (v163401 ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w186276))
              (derivative ((w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w186276))))
                ≠ 0 ∧
          w186276 (σ (z 0)) ≠ 0 ∧ w186276 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (w611698 (w452882.map (MvPolynomial.map σ)) (σ m0) q) = 0

def w040487 (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
    (m = a * N ∨ m + 1 = a * N) → ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam ∧
        v152075 G + w351061.ht α + w351061.ht β + v088786 lam ≤
          cS N m * (1 + v074802 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def w669579 (w335936 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F,
    v374654 N G →
    ∃ (G' : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 1 N G' α β lam ∧
      v152075 G' + w351061.ht α + w351061.ht β + v088786 lam ≤
        w335936 N * (1 + v088786 G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        w351061.ht (P j / P i) ≤ w335936 N * (1 + v088786 G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
          w351061.ht (P j / P i) ≤ w335936 N * (1 + v088786 G + w351061.ht t)

end w403962.w897473

import Mathlib
import P.M71087

noncomputable section
namespace w439130.D
open NumberField Polynomial

abbrev w387038 (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure w042895 (a N : ℕ) (G : (w387038 F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def v163401 (G H : (w387038 F)[X]) : w387038 F := Algebra.norm (w387038 F) (AdjoinRoot.mk G H)

def w269440 (i : Fin 2) (G : (w387038 F)[X]) : (w387038 F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def w900527 (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : (w387038 F)[X] :=
  C (MvPolynomial.C α) * w269440 0 G + C (MvPolynomial.C β) * w269440 1 G + C lam * derivative G

structure v999155 (a N : ℕ) (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : w042895 a N G
  w605702 : lam.IsHomogeneous (a - 1)
  w403806 : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : w387038 F, h ∣ v163401 G (derivative G) → h ∣ v163401 G (w900527 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def v374654 (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def w732003 (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section w075803
variable {F : Type} [Field F] [NumberField F]
def v088786 {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, w351061.ht (P.coeff m)
def v152075 (G : (w387038 F)[X]) : ℝ := ∑ i ∈ G.support, v088786 (G.coeff i)
def v074802 (f : F[X]) : ℝ := ∑ i ∈ f.support, w351061.ht (f.coeff i)
end w075803

def w745676 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        w351061.ht t ≤ A * (1 + v152075 G + w351061.ht α + w351061.ht β + v088786 lam + Real.log |(discr F : ℝ)|)

def w227225 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, w745676 a N d A

def w151421 (w160042 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, w745676 a N d (w160042 a N d)

def w503365 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ w151421 A

def w150587 (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      w351061.ht t ≤ A * (1 + v074802 f + Real.log |(discr F : ℝ)|)

def w876802 : Prop := ∀ N m d : ℕ, w732003 N m → ∃ A : ℝ, w150587 N m d A

def w134986 (w160042 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, w732003 N m → w150587 N m d (w160042 N m d)

def w125989 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ w134986 A

def w717058 (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, v374654 N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → w351061.ht (P j / P i) ≤ A * (1 + v088786 G + Real.log |(discr F : ℝ)|)

def w547639 : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, w717058 N d A

def w289856 (w160042 : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → w717058 N d (w160042 N d)

def w533638 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ w289856 A

end w439130.D

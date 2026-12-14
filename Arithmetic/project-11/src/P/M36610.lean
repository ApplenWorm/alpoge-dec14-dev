import P.M27943

noncomputable section

namespace w403962.w897473.v976533

open NumberField Polynomial

section
variable {F : Type} [Field F]

structure w385351 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

noncomputable def v438406 (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)

noncomputable def w227320 (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) :
    (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

noncomputable def w287785 (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * w227320 0 G + C (MvPolynomial.C β) * w227320 1 G +
    C lm * derivative G

structure w287168 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : w385351 a N G
  lam : lm.IsHomogeneous (a - 1)
  w403806 : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ v438406 G (derivative G) →
    h ∣ v438406 G (w287785 G α β lm) → h.totalDegree + 2 * N < a * N * (N - 1)

end

section
variable {F : Type} [Field F]
variable [NumberField F]

noncomputable def w485762 (P : MvPolynomial (Fin 2) F) : ℝ :=
  ∑ m ∈ P.support, w351061.ht (P.coeff m)

noncomputable def w062323 (G : (MvPolynomial (Fin 2) F)[X]) : ℝ :=
  ∑ i ∈ G.support, w485762 (G.coeff i)

end

section

def w515881 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F),
    w287168 a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    w351061.ht t ≤ A * (1 + w062323 G + w351061.ht α + w351061.ht β + w485762 lm +
      Real.log |(discr F : ℝ)|)

def w165611 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, w515881 a N d A

def w073837 : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, w515881 a N d (A (a, N, d))

theorem w303675 {a N d : ℕ} {A : ℝ} (h : w439130.D.w745676 a N d A) : w515881 a N d A :=
  fun F _ _ hd G α β lm hD ↦
    h F hd G α β lm
      ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.w403806, hD.R⟩

theorem w073710 (h : w439130.D.w227225) : w165611 :=
  fun a N d ↦ (h a N d).imp fun _ ↦ w303675

theorem w228964 (h : w439130.D.w503365) : w073837 :=
  let ⟨A, hA, hc⟩ := h
  ⟨fun q ↦ A q.1 q.2.1 q.2.2, hA, fun a N d ↦ w303675 (hc a N d)⟩

end

theorem w085345 : w165611 :=
  w073710 w305037

theorem w902140 : w073837 :=
  w228964 w236926

end w403962.w897473.v976533

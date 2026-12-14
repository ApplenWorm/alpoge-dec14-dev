import P.M95459

namespace w439130.w495104
open NumberField Polynomial
section
variable {F : Type} [Field F]
structure w042895 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))
noncomputable def v163401 (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)
noncomputable def w269440 (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) : (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))
noncomputable def w900527 (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * w269440 0 G + C (MvPolynomial.C β) * w269440 1 G + C lm * derivative G
structure v999155 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : w042895 a N G
  lam : lm.IsHomogeneous (a - 1)
  w403806 : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ v163401 G (derivative G) → h ∣ v163401 G (w900527 G α β lm) →
    h.totalDegree + 2 * N < a * N * (N - 1)
variable [NumberField F]
noncomputable def v088786 (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, w351061.ht (P.coeff m)
noncomputable def v152075 (G : (MvPolynomial (Fin 2) F)[X]) : ℝ := ∑ i ∈ G.support, v088786 (G.coeff i)
end
def w745676 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F), v999155 a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    w351061.ht t ≤ A * (1 + v152075 G + w351061.ht α + w351061.ht β + v088786 lm + Real.log |(discr F : ℝ)|)
def w546953 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, w745676 a N d A
def w798464 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, w745676 a N d (A (a, N, d))

theorem w108470 {a N d : ℕ} {A : ℝ} (h : w439130.D.w745676 a N d A) : w745676 a N d A := by
  intro F _ _ hd G α β lm hD s t hst
  exact h F hd G α β lm ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.w403806, hD.R⟩ s t hst

theorem w147603 (h : w439130.D.w227225) : w546953 := fun a N d => (h a N d).imp fun _ => w108470

theorem w436241 (h : w439130.D.w503365) : w798464 := by
  obtain ⟨A, hA, hc⟩ := h
  exact ⟨fun q => A q.1 q.2.1 q.2.2, hA, fun a N d => w108470 (hc a N d)⟩

end w439130.w495104

import P.M88220
import P.M66836

section

noncomputable section
namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697
open MvPolynomial w439130.V.w618655

namespace w982271

def w630204 {d : ℕ} {τ : Type} (u : Fin d → τ) : Polynomial (MvPolynomial τ ℤ) :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (X (u i)) * Polynomial.X ^ (i : ℕ)

theorem w112817 {d : ℕ} {τ : Type} (u : Fin d → τ) (k : ℕ) :
    v992012 (d + 2) ((w630204 u).coeff k) := by
  have h₁ : v992012 (d + 1) ((Polynomial.X ^ d : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
    rw [Polynomial.coeff_X_pow]
    split_ifs
    · exact w408800.v483322.w450958.w586498 (g := 1) (by omega)
        (by simpa using w408800.v483322.w450958.w191211 (σ := τ) (g := 1) (m := 1)
              (by norm_num))
    · exact w408800.v483322.w450958.w231464 _
  have h₂ : v992012 (d + 1)
      ((∑ i : Fin d, Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k) := by
    rw [Polynomial.finsetSum_coeff]
    have h := w408800.v483322.w450958.w418337 (g := 1) Finset.univ
      (fun i : Fin d => (Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k)
      (fun i _ => by
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact w408800.v483322.w450958.w721313 _
        · exact w408800.v483322.w450958.w231464 _)
    rw [Finset.card_univ, Fintype.card_fin, add_comm] at h
    exact h
  rw [w630204, Polynomial.coeff_add]
  exact w408800.v483322.w450958.w586498
      (by omega) (w408800.v483322.w450958.w996726 h₁ h₂)

theorem w080009 {d : ℕ} {τ A : Type} [CommRing A] [Nontrivial A] (u : Fin d → τ)
    (z : Fin d → A) (y : τ → A)
    (hy : y ∘ u = w018697.v716576 z) :
    (w630204 u).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom =
      ∏ a, (Polynomial.X - Polynomial.C (z a)) := by
  set P : Polynomial A := ∏ a, (Polynomial.X - Polynomial.C (z a)) with hP
  have w295639 : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _
      => Polynomial.monic_X_sub_C (z a)
  have w795580 : P.natDegree = d := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
    simp
  conv_rhs => rw [w295639.as_sum, w795580, ← Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i) d]
  rw [w630204, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have := congrFun hy i
  simp only [Function.comp_apply] at this
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, this, w018697.v716576, hP]

theorem w875049 {τ A : Type} [CommRing A] (x : A) (y : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    ((optionEquivLeft ℤ τ H).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom).eval x =
      aeval (fun o : Option τ => o.elim x y) H := by
  simp only [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

end w982271

open w982271 in
theorem w417428 : w018697.w982271 := by
  intro _ g d τ u H hH
  classical
  have hh : w596923 g (optionEquivLeft ℤ τ H) :=
      w408800.v483322.w450958.w670129 hH
  refine ⟨Polynomial.resultant (w630204 u) (optionEquivLeft ℤ τ H) d g, ?_, ?_⟩
  · have hM : ∀ i j, v992012 (d + g + 2)
      (Polynomial.sylvester (w630204 u) (optionEquivLeft ℤ τ H) d g i j) := by
      intro i j
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact w408800.v483322.w450958.w586498 (by omega) (hh.2 _)
        · exact w408800.v483322.w450958.w231464 _
      | right j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact w408800.v483322.w450958.w586498 (by omega) (w112817 u _)
        · exact w408800.v483322.w450958.w231464 _
    have w557112 := w408800.v483322.w450958.w975226 _ hM
    rw [Fintype.card_fin] at w557112
    refine w408800.v483322.w450958.w586498 ?_ w557112
    nlinarith
  · intro A _ z y hy
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    set φ : MvPolynomial τ ℤ →+* A := (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom with hφ
    have hle : ((optionEquivLeft ℤ τ H).map φ).natDegree ≤ g :=
        Polynomial.natDegree_map_le.trans hh.1
    have w795580 : (∏ a, (Polynomial.X - Polynomial.C (z a))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
      simp
    have w728137 := Polynomial.resultant_prod_left Finset.univ
        (fun a => Polynomial.X - Polynomial.C (z a))
      ((optionEquivLeft ℤ τ H).map φ) g (by simp) hle
    rw [w795580] at w728137
    calc aeval y (Polynomial.resultant (w630204 u) (optionEquivLeft ℤ τ H) d g)
        = φ (Polynomial.resultant (w630204 u) (optionEquivLeft ℤ τ H) d g) := rfl
      _ = Polynomial.resultant ((w630204 u).map φ) ((optionEquivLeft ℤ τ H).map φ) d g :=
          (Polynomial.resultant_map_map _ _ _ _ φ).symm
      _ = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H := by
          rw [hφ, w080009 u z y hy, ← hφ, w728137]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hle, hφ,
            w875049]

end w403962.w179356.w018697

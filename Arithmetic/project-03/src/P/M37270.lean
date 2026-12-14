module
public import P.M89147
public import P.M84485
public import P.M31654

@[expose] public section

noncomputable section

open NumberField Polynomial
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : w767388 G)
  {i b : ℕ}
include hG

theorem w309741.w075540 {x y : K} {E N : F[X][Y]} (h : w309741 x y E)
    (hE : (w438057 F J).w284285.size E ≤ G^[i] b) (hN : N.degree < E.natDegree)
    (hu : w698571 F J x y (G^[i] b) (aevalAeval x y N)) :
    (w438057 F J).w284285.size N ≤ G^[i + 60] b := by
  obtain ⟨P, Q, hP, hQ, w307765, hPQ⟩ := hu
  have := h.v245173
  have w132949 : E.natDegree ≤ G^[i] b := (w438057 F J).v185148.v951357 hG hE
  have w398051 : Q.natDegree ≤ G^[i] b := (w438057 F J).v185148.v951357 hG hQ
  obtain ⟨u, v, -, -, huv, -, w573381⟩ := (w438057 F J).v185148.w677506 hG hE hQ w132949 w398051 le_rfl le_rfl
    (Or.inl h.v708298.ne')
  have hr0 : resultant E Q E.natDegree Q.natDegree ≠ 0 := by
    intro h0
    have hn := h.w842894 Q le_rfl
    rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn
    exact w307765 hn
  have key : N * C (resultant E Q E.natDegree Q.natDegree) = (P * v) %ₘ E := by
    refine sub_eq_zero.1 (h.w135402 ?_ ?_)
    · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C hr0]
        exact hN
      · exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    · have w076856 := h.aeval_eq_zero
      have hB := congrArg (aevalAeval x y) huv
      have w245098 := congrArg (aevalAeval x y) (modByMonic_add_div (P * v) E)
      simp only [map_add, map_mul, map_sub, w076856, zero_mul, add_zero, zero_add] at hB w245098 ⊢
      linear_combination (-(aevalAeval x y N)) * hB + (aevalAeval x y v) * hPQ - w245098
  have w403388 : (w438057 F J).w284285.size (P * v) ≤ G^[i + 10] b :=
    (w438057 F J).w284285.v904578 hG (hG.up hP (by omega)) w573381
  have w245098 : (w438057 F J).w284285.size ((P * v) %ₘ E) ≤ G^[i + 18] b :=
    (w438057 F J).v185148.w653387 hG w403388 (hG.up hE (by omega))
  have hres : (w438057 F J).v185148.size (resultant E Q E.natDegree Q.natDegree) ≤ G^[i + 5] b :=
    (w438057 F J).v185148.w014122 hG hE hQ w132949 w398051
  have w639332 : ∀ j, (w438057 F J).v185148.size (N.coeff j) ≤ G^[i + 35] b := fun j => by
    have hc := (w438057 F J).v185148.w940624 hG w245098 j
    have hj : N.coeff j * resultant E Q E.natDegree Q.natDegree = ((P * v) %ₘ E).coeff j := by
      rw [← key, coeff_mul_C]
    exact w431809 hG hr0 hj hc (hG.up hres (by omega))
  have w070265 : N.natDegree ≤ G^[i + 35] b :=
    hG.up ((natDegree_le_of_degree_le hN.le).trans w132949) (by omega)
  exact hG.up ((w438057 F J).v185148.w810820 hG w070265 w639332) (by omega)

end w439130.w250134

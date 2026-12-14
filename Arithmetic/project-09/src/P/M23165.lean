import P.M12723

noncomputable section

namespace w439130.v861911.v084879

open MvPolynomial

namespace w090265

theorem w886194 {F : Type} [Field F] {z y g : Fin 3 → F} (hg : g ≠ 0) (w101753 : g ⬝ᵥ z = 0)
    (hgy : g ⬝ᵥ y = 0) (hzy : LinearIndependent F ![z, y]) :
    ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • g := by
  have hw : crossProduct z y ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hzy
  have w168253 : crossProduct g (crossProduct z y) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hgy, dotProduct_comm z g, w101753, zero_smul, zero_smul, sub_zero]
  have w578199 : ¬ LinearIndependent F ![g, crossProduct z y] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact w168253
  rw [LinearIndependent.pair_iff' hg] at w578199
  push Not at w578199
  obtain ⟨c, hc⟩ := w578199
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hw (by rw [← hc, zero_smul])

theorem w866290 {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : w778724 Λ G) (hz : z ≠ 0) (w382856 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have hP : (algebraMap F (AlgebraicClosure F) ∘ z) ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congr_fun h i
    simpa using this
  have hPG : aeval (algebraMap F (AlgebraicClosure F) ∘ z) G = 0 := by
    rw [aeval_algebraMap_apply]
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr w382856
  obtain ⟨c, hc, -⟩ := hG _ hP hPG
  intro h
  apply hc
  rw [aeval_algebraMap_apply]
  exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr (congr_fun h c)

theorem w822211 {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous N) (w382856 : eval z G = 0) : (fun i => eval z (pderiv i G)) ⬝ᵥ z = 0 := by
  have h := congr_arg (eval z) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, w382856, smul_zero] at h
  rw [dotProduct, ← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem w999976 {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z y : Fin 3 → F}
    (hy : v864413 (fun _ : Unit => G) z y) : (fun i => eval z (pderiv i G)) ⬝ᵥ y = 0 := by
  rw [dotProduct, ← hy ()]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end w090265

theorem w121068 : w090265 := by
  intro N F _ Λ G z y hG hsmooth w382856 hy hzy
  have hz : z ≠ 0 := by simpa using hzy.ne_zero 0
  exact w090265.w886194 (w090265.w866290 hsmooth hz w382856)
    (w090265.w822211 hG w382856) (w090265.w999976 hy) hzy

end w439130.v861911.v084879

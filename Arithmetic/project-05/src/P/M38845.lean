module
public import P.M61783

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

namespace w356086

theorem w581025 {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  have key : ∀ i ∈ Finset.range (p.totalDegree + 1), ∀ j ∈ Finset.range (q.totalDegree + 1),
      homogeneousComponent (p.totalDegree + q.totalDegree)
          (homogeneousComponent i p * homogeneousComponent j q) =
        if i = p.totalDegree ∧ j = q.totalDegree then
          homogeneousComponent i p * homogeneousComponent j q else 0 := by
    intro i hi j hj
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j q)))]
    simp only [Finset.mem_range] at hi hj
    exact if_congr (by omega) rfl rfl
  have e : p * q = ∑ i ∈ Finset.range (p.totalDegree + 1), ∑ j ∈ Finset.range (q.totalDegree + 1),
      homogeneousComponent i p * homogeneousComponent j q := by
    rw [← Finset.sum_mul_sum, sum_homogeneousComponent, sum_homogeneousComponent]
  rw [e, map_sum,
    Finset.sum_congr rfl fun i hi => (map_sum _ _ _).trans (Finset.sum_congr rfl fun j hj => key i hi j hj)]
  simp [ite_and]

theorem w867382 {F : Type*} [Field F] {W d : MvPolynomial (Fin 2) F} {D : ℕ}
    (hW : W.IsHomogeneous D) (w547309 : W ≠ 0) (hd : d ∣ W) (hu : ¬ IsUnit d) :
    0 < d.totalDegree ∧ homogeneousComponent d.totalDegree d ∣ W := by
  obtain ⟨q, rfl⟩ := hd
  have w579870 : d ≠ 0 := left_ne_zero_of_mul w547309
  have w190203 : q ≠ 0 := right_ne_zero_of_mul w547309
  refine ⟨Nat.pos_of_ne_zero fun h => hu ?_, ?_⟩
  · rw [totalDegree_eq_zero_iff_eq_C.1 h] at w579870 ⊢
    exact (Ne.isUnit fun h0 => w579870 (by rw [h0, map_zero])).map C
  · have w795580 : D = d.totalDegree + q.totalDegree := by
      rw [← hW.totalDegree w547309, totalDegree_mul_of_isDomain w579870 w190203]
    refine ⟨homogeneousComponent q.totalDegree q, ?_⟩
    rw [← w581025, ← w795580, homogeneousComponent_eq_self hW]

theorem w186810 {K : Type*} [Field K] [IsAlgClosed K] {h : MvPolynomial (Fin 2) K}
    {n : ℕ} (hh : h.IsHomogeneous n) (hn : 0 < n) : ∃ x : Fin 2 → K, x ≠ 0 ∧ eval x h = 0 := by
  set g : Polynomial K := aeval ![Polynomial.X, 1] h with hg
  have hgh : g.homogenize n = h := Polynomial.homogenize_eq_of_isHomogeneous hh hg.symm
  by_cases h0 : g.natDegree = 0
  · refine ⟨![1, 0], fun e => by simpa using congr_fun e 0, ?_⟩
    rw [← hgh, Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.homogenize_C]
    simp [hn.ne']
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g fun e => h0 (Polynomial.natDegree_eq_of_degree_eq_some e)
    refine ⟨![z, 1], fun e => by simpa using congr_fun e 1, ?_⟩
    have w000881 : ∀ p : MvPolynomial (Fin 2) K,
        Polynomial.eval z (aeval ![Polynomial.X, 1] p) = eval ![z, 1] p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => fin_cases i <;> simp [hp]
    rw [← w000881, ← hg]
    exact hz

end w356086

open w356086 in
theorem w594748 : w356086 := by
  intro F _ U V D D' hU hV w579418 d hdU w553822
  by_contra hu
  have w713276 : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    have := w579418 ![1, 0] (by simp [hc.1]) (by simp [hc.2])
    simpa using congr_fun this 0
  have hpos : 0 < d.totalDegree ∧ ∀ {W : MvPolynomial (Fin 2) F} {E : ℕ}, W.IsHomogeneous E → d ∣ W →
      homogeneousComponent d.totalDegree d ∣ W := by
    refine ⟨?_, fun {W E} hW w163277 => ?_⟩
    · rcases w713276 with h | h
      · exact (w867382 hU h hdU hu).1
      · exact (w867382 hV h w553822 hu).1
    · by_cases w547309 : W = 0
      · rw [w547309]; exact dvd_zero _
      · exact (w867382 hW w547309 w163277 hu).2
  set t := homogeneousComponent d.totalDegree d
  obtain ⟨x, hx0, hx⟩ := w186810
    ((homogeneousComponent_isHomogeneous d.totalDegree d).map (algebraMap F (AlgebraicClosure F))) hpos.1
  have hxt : aeval x t = 0 := by rwa [eval_map, ← aeval_def] at hx
  have w069456 : ∀ {W : MvPolynomial (Fin 2) F}, t ∣ W → aeval x W = 0 := by
    rintro W ⟨q, rfl⟩
    rw [map_mul, hxt, zero_mul]
  exact hx0 (w579418 x (w069456 (hpos.2 hU hdU)) (w069456 (hpos.2 hV w553822)))

end w439130.w165611

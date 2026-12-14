import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w144561

open MvPolynomial w439130.V.w052580

def w475112 {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i ∈ Finset.range (e + 1), X 0 ^ (e - i) * homogeneousComponent i g

theorem w799693 {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    (w475112 e g).IsHomogeneous e := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) (0 : Fin (n + 1)) (e - i)).mul
    (homogeneousComponent_isHomogeneous i g)
  rwa [Nat.sub_add_cancel hi'] at this

theorem w051840 {n e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    ∑ i ∈ Finset.range (e + 1), homogeneousComponent i g = g := by
  conv_rhs => rw [← sum_homogeneousComponent g]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at *
    omega
  · intro i _ hi
    apply homogeneousComponent_eq_zero
    simp only [Finset.mem_range] at hi
    omega

theorem w212706 {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (y : Fin (n + 1) → A)
    (hy : y 0 = 1) {e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    aeval y (w475112 e g) = aeval y g := by
  conv_rhs => rw [← w051840 g he]
  simp [w475112, map_sum, hy]

theorem v950857 {K : Type} [Field K] [Algebra ℂ K] (X : v827334 ℂ K)
    (h : MvPolynomial (Fin (X.M + 1)) ℂ) (hh : aeval X.x h ≠ 0) :
    ∃ y, w405265 X y ∧ y 0 = 1 ∧ aeval y h ≠ 0 := by
  classical
  set P : Ideal (MvPolynomial (Fin (X.M + 1)) ℂ) := RingHom.ker (aeval (R := ℂ) X.x)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hP : h ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    exact fun hm => hh (RingHom.mem_ker.mp hm)
  simp only [mem_vanishingIdeal_iff, not_forall] at hP
  obtain ⟨y, hy, hyh⟩ := hP
  have h0 : y 0 = 1 := by
    have hm : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin (X.M + 1)) ℂ) ∈ P := by
      rw [RingHom.mem_ker]
      simp [w439130.V.w052580.v827334.x_zero]
    have := hy _ hm
    simp only [map_sub, aeval_X, map_one] at this
    exact sub_eq_zero.mp this
  refine ⟨y, ⟨fun hz => ?_, fun G e _ hG => hy G (RingHom.mem_ker.mpr hG)⟩, h0, hyh⟩
  have := congrFun hz 0
  simp [h0] at this

end w144561

theorem w144561 : w848916 := by
  intro K _ _ X
  classical
  refine ⟨fun G e _ w264725 => ?_, fun T => ?_⟩
  · by_contra w713276
    obtain ⟨y, hy, -, w312585⟩ := w439130.w691679.w144561.v950857 X G w713276
    exact w312585 (w264725 y hy)
  · have rep : ∀ r : K, ∃ g h : MvPolynomial (Fin (X.M + 1)) ℂ,
        MvPolynomial.aeval X.x h ≠ 0 ∧
          r = MvPolynomial.aeval X.x g / MvPolynomial.aeval X.x h := by
      intro r
      obtain ⟨a, s, ha, hs, hs0, rfl⟩ := w997823 X 0 r
      have hx : (fun i => X.x i / X.x 0) = X.x := by
        funext i
        rw [X.x_zero, div_one]
      rw [w439130.V.w052580.v827334.w667821, hx, Algebra.adjoin_range_eq_range_aeval] at ha hs
      obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).mp ha
      obtain ⟨h, rfl⟩ := (AlgHom.mem_range _).mp hs
      exact ⟨g, h, hs0, rfl⟩
    choose g h hh hr using rep
    have w728137 : MvPolynomial.aeval X.x (∏ r ∈ T, h r) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r _ => hh r
    obtain ⟨y, hy, hy0, hyh⟩ := w439130.w691679.w144561.v950857 X _ w728137
    rw [map_prod] at hyh
    refine ⟨y, hy, fun r w287887 => ?_⟩
    have hyr : MvPolynomial.aeval y (h r) ≠ 0 := Finset.prod_ne_zero_iff.mp hyh r w287887
    set e := max (g r).totalDegree (h r).totalDegree
    have hg : (g r).totalDegree ≤ e := le_max_left _ _
    have hh' : (h r).totalDegree ≤ e := le_max_right _ _
    refine ⟨_, w439130.w691679.w144561.w475112 e (g r),
      w439130.w691679.w144561.w475112 e (h r), e,
      w439130.w691679.w144561.w799693 e _,
      w439130.w691679.w144561.w799693 e _, ?_, ?_, rfl⟩
    · rwa [w439130.w691679.w144561.w212706 y hy0 _ hh']
    · rw [w439130.w691679.w144561.w212706 X.x X.x_zero _ hg,
        w439130.w691679.w144561.w212706 X.x X.x_zero _ hh']
      exact hr r

end w439130.w691679

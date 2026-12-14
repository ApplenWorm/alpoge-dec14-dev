import P.M50804
import P.M56468

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem w353276 (hinj : Function.Injective β)
    (hq : w792472 β)
    (w005232 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (w966123 β : ℂ))
    (w059454 : (Q i₀).natDegree = w146320 β Q) (hj : j ∈ w141269 β)
    (w095346 : β j ≠ (w966123 β : ℂ)) (w950678 : (Q j).natDegree = w146320 β Q)
    (he : 1 ≤ w146320 β Q) (hD : w612299 β Q = 6) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧ j ≠ i₀ ∧ j' ≠ i₀ ∧
      j' ≠ j ∧ w141269 β = {i₀, j, j'} ∧ w146320 β Q = 1 := by
  classical
  obtain ⟨w112245, -⟩ :=
    w527588 hinj hq w005232 hi₀ w059454 hj w095346 w950678
  have he1 : w146320 β Q = 1 := by omega
  obtain ⟨j', w629433, w894749⟩ := w005232 j
  have hji : j ≠ i₀ := fun h => w095346 (h ▸ hi₀)
  have w200045 : j' ≠ i₀ := by
    intro h
    apply w095346
    have h2 := congrArg (starRingEnd ℂ) (w629433.symm.trans (congrArg β h))
    rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
    exact h2
  have w223493 : j' ≠ j := fun h =>
    w586237 hinj hq hi₀ hj hji (by rw [← w629433, h])
  have w684318 : j' ∈ w141269 β := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [w629433, Complex.norm_conj]
    exact (Finset.mem_filter.1 hj).2
  have w510295 := w002224 hi₀
  have w237745 : (Q j').natDegree = (Q j).natDegree := by
    rw [w894749, natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have hsub : ({i₀, j, j'} : Finset (Fin s)) ⊆ w141269 β := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [w510295, hj, w684318]
  have hsum : ∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), ((Q i).natDegree + 1) = 6 := by
    rw [Finset.sum_insert (by simp [hji.symm, w200045.symm]), Finset.sum_pair w223493.symm, w237745]
    omega
  have heq : w141269 β = {i₀, j, j'} := by
    refine (Finset.Subset.antisymm hsub fun i hi => ?_).symm
    by_contra hiS
    have h1 : ∑ t ∈ insert i ({i₀, j, j'} : Finset (Fin s)), ((Q t).natDegree + 1) ≤
        w612299 β Q := Finset.sum_le_sum_of_subset (Finset.insert_subset hi hsub)
    rw [Finset.sum_insert hiS, hsum, hD] at h1
    omega
  exact ⟨j', w629433, w894749, hji, w200045, w223493, heq, he1⟩

theorem w289591 {i₀ j j' : Fin s} (hji : j ≠ i₀) (w200045 : j' ≠ i₀) (w223493 : j' ≠ j)
    (T : Fin s → ℂ) (hT : T j' = starRingEnd ℂ (T j)) :
    (∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), T i).re = (T i₀).re + 2 * (T j).re := by
  rw [Finset.sum_insert (by simp [hji.symm, w200045.symm]), Finset.sum_pair w223493.symm, hT,
    Complex.add_re, Complex.add_re, Complex.conj_re]
  ring

theorem w496826 {P : ℂ[X]} (hP : P.natDegree ≤ 1) (y : ℂ) :
    P.eval y = P.coeff 0 + P.coeff 1 * y := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]

theorem w156805 {i₀ j j' : Fin s} (hρ : w966123 β ≠ 0)
    (hi₀ : β i₀ = (w966123 β : ℂ)) (w629433 : β j' = starRingEnd ℂ (β j))
    (w894749 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (w200045 : j' ≠ i₀) (w223493 : j' ≠ j)
    (hdom : w141269 β = {i₀, j, j'}) (h₀ : (Q i₀).natDegree ≤ 1)
    (hj1 : (Q j).natDegree ≤ 1) (x : ℝ) (m : ℕ) :
    w035868 β Q x m = w966123 β ^ m *
      (x * (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / w966123 β) ^ m).re) +
        (((Q i₀).coeff 0).re + 2 * ((Q j).coeff 0 * (β j / w966123 β) ^ m).re)) := by
  set ρ := w966123 β with w782590
  have w770969 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have w670198 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ w770969]
  have w751845 : ((Q j).map (starRingEnd ℂ)).natDegree ≤ 1 := by
    rwa [natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have w767604 : (Q j').eval (x : ℂ) * β j' ^ m =
      starRingEnd ℂ ((Q j).eval (x : ℂ) * β j ^ m) := by
    rw [w894749, w629433, w496826 w751845, w496826 hj1, coeff_map,
      coeff_map]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal]
  unfold w035868
  rw [hdom]
  refine (w289591 hji w200045 w223493 (fun i => (Q i).eval (x : ℂ) * β i ^ m) w767604).trans ?_
  simp only [hi₀, w670198, w496826 h₀, w496826 hj1, mul_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem w866339 {i₀ j j' : Fin s} (hρ : w966123 β ≠ 0)
    (hi₀ : β i₀ = (w966123 β : ℂ)) (w629433 : β j' = starRingEnd ℂ (β j))
    (w894749 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (w200045 : j' ≠ i₀) (w223493 : j' ≠ j)
    (hdom : w141269 β = {i₀, j, j'}) (he1 : w146320 β Q = 1) (m : ℕ) :
    w570454 β Q m = w966123 β ^ m *
      (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / w966123 β) ^ m).re) := by
  set ρ := w966123 β with w782590
  have w770969 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have w670198 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ w770969]
  have w767604 : (Q j').coeff 1 * β j' ^ m = starRingEnd ℂ ((Q j).coeff 1 * β j ^ m) := by
    rw [w894749, w629433, coeff_map, map_mul, map_pow]
  unfold w570454
  rw [hdom, he1]
  refine (w289591 hji w200045 w223493 (fun i => (Q i).coeff 1 * β i ^ m) w767604).trans ?_
  simp only [hi₀, w670198, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem w853229 (hinj : Function.Injective β) (hq : w792472 β)
    (w005232 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (w966123 β : ℂ))
    (w059454 : (Q i₀).natDegree = w146320 β Q) (hj : j ∈ w141269 β)
    (w095346 : β j ≠ (w966123 β : ℂ)) (w950678 : (Q j).natDegree = w146320 β Q)
    (he : 1 ≤ w146320 β Q) (hD : w612299 β Q = 6)
    (w854758 : ¬w940569 7 β Q) (hst : ¬w389237 β Q) (w760782 : ¬w643925 β Q) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧
      Q i₀ = (Q i₀).map (starRingEnd ℂ) ∧ (Q j).coeff 1 ≠ 0 ∧
      ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ ∧ ‖β j / w966123 β‖ = 1 ∧
      (∀ n : ℕ, 0 < n → (β j / w966123 β) ^ n ≠ 1) ∧
      ∀ (A : ℝ) (z c : ℂ), A = ((Q i₀).coeff 1).re →
        z = -2 * starRingEnd ℂ ((Q j).coeff 1) / A → c = (Q j).coeff 0 * z →
        ‖z‖ = 1 ∧ 0 < A ∧
        ((((Q i₀).coeff 0).re + 2 * c.re < 0) ∨
          (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ 7 * A ≤ |-2 * c.im|)) ∧
        ∀ (x : ℝ) (m : ℕ), w035868 β Q x m = w966123 β ^ m *
          ((A * x + -2 * c.re) * (1 - ((β j / w966123 β) ^ m / z).re) +
            -2 * c.im * ((β j / w966123 β) ^ m / z).im +
              (((Q i₀).coeff 0).re + 2 * c.re)) := by
  classical
  obtain ⟨j', w629433, w894749, hji, w200045, w223493, hdom, he1⟩ :=
    w353276 hinj hq w005232 hi₀ w059454 hj w095346 w950678 he hD
  have w401770 : w966123 β ≠ 0 := fun h => hq.1 i₀ (by rw [hi₀, h, Complex.ofReal_zero])
  have w083854 : 0 < w966123 β := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm w401770)
  have w435385 := w156805 w401770 hi₀ w629433 w894749 hji w200045 w223493 hdom
    (w059454.trans he1).le (w950678.trans he1).le
  have hlead := w866339 w401770 hi₀ w629433 w894749 hji w200045 w223493 hdom he1
  set ρ := w966123 β with w782590
  set l := β j / (ρ : ℂ) with hl
  obtain ⟨i', w202828, w180561⟩ := w005232 i₀
  have hi' : i' = i₀ := hinj (by rw [w202828, hi₀, Complex.conj_ofReal])
  have w688553 : Q i₀ = (Q i₀).map (starRingEnd ℂ) := by rw [← w180561, hi']
  have hb1 : (Q j).coeff 1 ≠ 0 := by
    have w871645 : (Q j).natDegree = 1 := w950678.trans he1
    have w868916 : Q j ≠ 0 := fun h => by simp [h] at w871645
    have h1 := leadingCoeff_ne_zero.mpr w868916
    rwa [leadingCoeff, w871645] at h1
  have w239942 : ‖l‖ = 1 := by
    rw [hl, norm_div, (Finset.mem_filter.1 hj).2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos w083854, div_self w401770]
  have hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1 := by
    intro n hn
    rw [hl, ← hi₀]
    exact hq.2 j i₀ hji n hn
  have hnl : ∀ m : ℕ, 0 ≤ ((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * l ^ m).re := by
    intro m
    have h1 : 0 ≤ w570454 β Q m := not_lt.mp fun h => w760782 ⟨m, h⟩
    rw [hlead m] at h1
    exact (mul_nonneg_iff_of_pos_left (pow_pos w083854 m)).mp h1
  have hA : ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
    refine le_antisymm ?_ (w042915 w239942 hlr hnl)
    by_contra hlt
    obtain ⟨X, hX⟩ := w815573 (b₀ := (Q j).coeff 0)
      (a₀ := ((Q i₀).coeff 0).re) w239942 (not_le.mp hlt)
    exact hst ⟨X, fun x hx m => by
      rw [w435385 x m]
      exact mul_nonneg (pow_nonneg w083854.le m) (hX x hx m)⟩
  refine ⟨j', w629433, w894749, w688553, hb1, hA, w239942, hlr, fun A z c w948971 hz hc => ?_⟩
  have w872332 : ‖(Q j).coeff 1‖ = A / 2 := by rw [w948971, hA]; ring
  have w921895 : 0 < A := by
    rw [w948971, hA]
    exact mul_pos two_pos (norm_pos_iff.mpr hb1)
  have w539986 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w921895.ne'
  have h2n : ‖(-2 : ℂ)‖ = 2 := by simp
  have w922698 : ‖z‖ = 1 := by
    rw [hz, norm_div, norm_mul, h2n, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos w921895, w872332]
    field_simp
  have w333658 : z ≠ 0 := fun h => by rw [h, norm_zero] at w922698; exact zero_ne_one w922698
  have w917417 : (Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1) = (((A / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', w872332, Complex.ofReal_pow]
  have w736329 : (Q j).coeff 1 * z = ((-(A / 2) : ℝ) : ℂ) := by
    calc (Q j).coeff 1 * z = -2 * ((Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1)) / A := by
          rw [hz]; ring
      _ = -2 * (((A / 2) ^ 2 : ℝ) : ℂ) / A := by rw [w917417]
      _ = ((-(A / 2) : ℝ) : ℂ) := by
          rw [div_eq_iff w539986]
          push_cast
          ring
  have w353262 : ∀ (x : ℝ) (m : ℕ), w035868 β Q x m = ρ ^ m *
      ((A * x + -2 * c.re) * (1 - (l ^ m / z).re) + -2 * c.im * (l ^ m / z).im +
        (((Q i₀).coeff 0).re + 2 * c.re)) := by
    intro x m
    have e1 : (Q j).coeff 1 * l ^ m = ((Q j).coeff 1 * z) * (l ^ m / z) := by field_simp
    have e0 : (Q j).coeff 0 * l ^ m = ((Q j).coeff 0 * z) * (l ^ m / z) := by field_simp
    rw [w435385 x m, e1, e0, w736329, ← hc, Complex.re_ofReal_mul, Complex.mul_re, ← w948971]
    ring
  have hw : ∀ m : ℕ, ‖l ^ m / z‖ = 1 := fun m => by
    rw [norm_div, norm_pow, w239942, one_pow, w922698, div_one]
  have hstab : ¬(0 < ((Q i₀).coeff 0).re + 2 * c.re ∨
      (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ -2 * c.im = 0)) := by
    intro hg
    obtain ⟨X, hX⟩ := w333692 (C := -2 * c.re) w921895 hg
    refine hst ⟨X, fun x hx m => ?_⟩
    have hw0 : l ^ m / z ≠ 0 := fun h => by
      have := hw m
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hcos := Complex.cos_arg hw0
    have w841675 := Complex.sin_arg (l ^ m / z)
    rw [hw m, div_one] at hcos w841675
    rw [w353262 x m]
    refine mul_nonneg (pow_nonneg w083854.le m) ?_
    have h1 := hX x hx (Complex.arg (l ^ m / z))
    rwa [hcos, w841675] at h1
  refine ⟨w922698, w921895, ?_, w353262⟩
  rcases lt_trichotomy (((Q i₀).coeff 0).re + 2 * c.re) 0 with hg | hg | hg
  · exact Or.inl hg
  · refine Or.inr ⟨hg, not_lt.mp fun h7 => ?_⟩
    rcases eq_or_ne (-2 * c.im) 0 with hB | hB
    · exact hstab (Or.inr ⟨hg, hB⟩)
    · exact w854758 ⟨l, z, A, -2 * c.im, -2 * c.re, w239942, w922698, w921895, abs_pos.mpr hB, h7,
        fun x m => by rw [w353262 x m, hg, add_zero]⟩
  · exact absurd (Or.inl hg) hstab

end w439130.v447140.v204334

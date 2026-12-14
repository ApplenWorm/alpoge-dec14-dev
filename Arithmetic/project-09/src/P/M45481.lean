import P.M61363
import P.M50942
import P.M39666
import P.M11782
import P.M49634

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194

variable {N n : ℕ}

open w648255 w055871 w698217 w602534

theorem w871318 : w650673 := by
  intro _ w713519 w501723 _ w819823 w912555 w864562 w977455 w693085 w746598 w840907 N n C δ φ hδ hsup
  have hφ : v935088 φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := w864562 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨w599387, w536135⟩ := w912555 N n C.toCone T
  obtain ⟨w253276, w137398⟩ := hA₀ w599387
  obtain ⟨ρ, hρ, w517110, hT₄⟩ := w977455 N n C.toCone (max w599387 (3 * |w253276| + 2 * w253276 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal))
  obtain ⟨w259427, w120139⟩ := w840907 N (max (max w599387 (3 * |w253276| + 2 * w253276 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal)) (N * w599387))
  set w934137 := 3 * |w253276| + 2 * w253276 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal with w933533
  set w510360 := max (max w599387 w934137) (N * w599387) with w706548
  set w138478 := max (max w510360 w517110) w259427 with w318454
  have w576119 : w599387 ≤ w138478 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have w610490 : w934137 ≤ w138478 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have w588631 : w517110 ≤ w138478 := le_trans (le_max_right _ _) (le_max_left _ _)
  have w661456 : w259427 ≤ w138478 := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with w539508
  have w018422 : 0 < η' := by positivity
  have w000881 := ((w693085 N n C δ φ ρ w138478 hφ hρ η' w018422).and (w746598 N n C.toCone ρ w138478 hρ η' w018422)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, w036893⟩, hs⟩ := w000881.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X B L w983376 hadm hmax
  obtain ⟨w009972, L', w604525, w203289, w825584, w841737⟩ := w536135 X B L w983376
  set X₁ : ℂ → v506607 N := fun z => exp (w009972 z) • X z with hX₁
  have w093696 : AnalyticOnNhd ℂ X (closedBall 0 1) := w983376.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738 := fun z hz => (w983376.1 z hz).1.1
  have w242327 : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := w203289.2.1.1
  have w046953 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.w715738 := fun z hz => (w203289.1 z hz).1.1
  obtain ⟨w930135, w787098, w385328⟩ := w266769 w819823 w501723 C (δ := δ) hφ w093696 (e := fun z => exp (w009972 z))
    (fun z hz => (w604525 z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have w862945 : C.v732368 x X₁ := w930135 x ⟨c₀, hc₀⟩
  have w340913 : C.w464261 δ φ ε X ≤ C.w464261 δ φ ε X₁ := by
    simp only [w109341.w464261]
    have h3 : w189011 (X₁ 0) (deriv X₁ 0) = w189011 (X 0) (deriv X 0) := w385328
    have h2 : C.v867252 δ φ X₁ = C.v867252 δ φ X := w787098
    rw [h3, h2]
    nlinarith [w841737, hε]
  have w388882 : ∀ Y, C.v732368 x Y → C.w464261 δ φ ε Y ≤ C.w464261 δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, w224255, hbF, w418262, w577920⟩ := w137398 X₁ B L' w203289 w825584
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := w224255.1
  have w779601 : ∀ y : v506607 N, y ≠ 0 → ∀ V, 0 ≤ w189011 y V := fun y hy V => ((w501723 N 0).2 y hy).2 V |>.2.1
  have w725782 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (w046953 z hz).1
  have w195538 : A₀ ≤ max A₀ 0 := le_max_left _ _
  have w221249 : ∀ j, w646351 w138478 (fun z => z • b z j) ∧ deriv (fun z => z • b z j) 0 = b 0 j := fun j =>
    ⟨w225626 (w468191 w224255 j).1 w610490, (w468191 w224255 j).2⟩
  have w778637 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, C.v864413 (X₁ z) (z • b z j) := by
    intro j z hz i
    have := (hbF z hz).2.1 j.succ i
    simp only [Fin.cons_succ] at this
    rw [dotProduct_smul, this, smul_zero]
  have w626021 : C.w369756 w138478 X₁ B L' := w034216 w203289 w576119
  have w419000 : ∀ j, ∃ Y, C.w505523 ρ w517110 X₁ (fun z => z • b z j) Y := fun j =>
    hT₄ X₁ B L' _ (w034216 w203289 (le_max_left _ _)) (w225626 (w468191 w224255 j).1 (le_max_right _ _))
      (by simp) (w778637 j)
  choose Y hY using w419000
  have w108896 : ∀ j, C.w505523 ρ w138478 X₁ (fun z => z • b z j) (Y j) := fun j => w225794 (hY j) w588631
  have w366659 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ w510360 * ‖X₁ z‖ := fun z hz =>
    (w189534 w203289 z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have w452258 : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ w259427 ∧
      w521612 X₁ (fun z => z • b z j) a ≤
        (∫ z in ball (0 : ℂ) 1, w292380 (fun t => w189011 (X₁ t) (t • b t j)) z 1) + 2 * max A₀ 0 * w075430 X₁ := by
    intro j
    refine w120139 X₁ (fun z => z • b z j) (max A₀ 0) (w225626 w203289.2.1 ((le_max_left _ _).trans (le_max_left _ _)))
      (w225626 (w468191 w224255 j).1 ((le_max_right _ _).trans (le_max_left _ _))) w366659 ?_
    intro z hz
    refine ⟨w825584 z hz, ?_⟩
    have w922698 : ‖z‖ = 1 := by simpa using hz
    have w100591 := sphere_subset_closedBall hz
    rw [w211992, w922698, one_pow, one_mul]
    refine le_trans ?_ ((w418262 z hz).2.1.trans w195538)
    exact Finset.single_le_sum (f := fun j => w189011 (X₁ z) (b z j)) (fun i _ => w779601 _ (w725782 z w100591) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using w452258
  have w424931 : ∀ j, w189011 (X₁ 0) (b 0 j) ≤ Real.circleAverage (fun z => C.v489398 δ φ (X₁ z) (z • b z j)) 0 1 +
      2 * η' + ε * (w521612 X₁ (fun z => z • b z j) (a j) + η') := by
    intro j
    obtain ⟨w906234, w970366⟩ := hsC X₁ B L' _ (Y j) w626021 (w221249 j).1 (w108896 j)
    obtain ⟨heI, w703266⟩ := w036893 X₁ B L' _ (Y j) (a j) w626021 (w221249 j).1 (w108896 j) (ha₁ j) ((ha₂ j).trans w661456)
    have key := w142022 (y := X₁ 0) (W := deriv X₁ 0) (U := b 0 j) (G := C.w464261 δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le w906234 heI ?_ w970366 w703266
    · simp only [w109341.w464261] at key
      have w344415 : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (w189011 (X₁ 0) (b 0 j) - (Real.circleAverage (fun z => C.v489398 δ φ (X₁ z) (z • b z j)) 0 1 +
          2 * η' + ε * (w521612 X₁ (fun z => z • b z j) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have w537519 : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨w817816, w299347, w597482, w948063⟩ := w018703 (w108896 j) w537519
    obtain ⟨w922698, hz2, hz3⟩ := w266769 w819823 w501723 C (δ := δ) hφ w817816 (e := fun z => exp (-t * a j z))
      (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp) (fun z _ => Complex.exp_ne_zero _) w299347
    have w038462 := w922698 x ⟨exp (w009972 0) * c₀, by rw [w597482]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := w388882 _ w038462
    simp only [w109341.w464261] at hg
    have e2 : C.v867252 δ φ (fun z => exp (-t * a j z) • Y j t z) = C.v867252 δ φ (Y j t) := hz2
    have w694113 : w189011 ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        w189011 (X₁ 0) (deriv X₁ 0 + t • b 0 j) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, w597482, w948063,
        (w221249 j).2]
    rw [e2, w694113] at hg
    simpa [w109341.w464261] using hg
  have w383438 := w989208 w819823 C (δ := δ) hφ w242327 hba w046953 (fun z hz => (w418262 z hz).1)
  have w400209 := w993331 X₁
  have w974015 : ∑ j, w521612 X₁ (fun z => z • b z j) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + w075430 X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right w195538 (by linarith : (0:ℝ) ≤ 1 + w075430 X₁), mul_nonneg hA₁ w400209]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => w424931 j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.v489398 δ φ (X₁ z) (z • b z j)) 0 1 + 2 * η' +
      ε * (w521612 X₁ (fun z => z • b z j) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.v489398 δ φ (X₁ z) (z • b z j)) 0 1 +
        ε * ∑ j, w521612 X₁ (fun z => z • b z j) (a j) + n * ((2 + ε) * η') := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  rw [hsplit] at hS
  have w101121 := mul_le_mul_of_nonneg_left w974015 hε.le
  have w004449 : (2 * n + 1) * max A₀ 0 * (1 + w075430 X₁) ≤ (2 * n + 1) * max A₀ 0 * (1 + w075430 X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w423364 := mul_le_mul_of_nonneg_left w004449 hε.le
  have w548040 : (n : ℝ) * ((2 + ε) * η') ≤ η := by
    have : (n : ℝ) * ((2 + ε) * η') = n / (n + 1) * η := by
      rw [w539508]; field_simp
    rw [this]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have w783849 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hg0 : 0 < v376252 (Fin.cons (X₁ 0) (b 0) : Fin (n + 1) → v506607 N) :=
    ((w501723 N (n + 1)).1 _).2.1.2 (hbF 0 w783849).2.2
  have w571516 := w605034 w501723 (w725782 0 w783849) hg0
  have w800715 := w338817 w819823 C hφ w242327 hba hbF (fun z hz => ⟨w825584 z hz, (w418262 z hz).2.2⟩)
  have hcmp := w918139 w819823 w501723 w713519 C hδ hφ w242327 w046953
  have w827762 : φ (X₁ 0) = φ x := by
    have hc : c₀ ≠ 0 := by
      rintro rfl
      exact (hXC 0 w783849).1 (by rw [hc₀, zero_smul])
    rw [show X₁ 0 = (exp (w009972 0) * c₀) • x by simp only [X₁, hc₀, smul_smul]]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.v867252 δ φ X₁ = C.v867252 δ φ X := w787098
  rw [w827762] at w800715
  have hfin : (n : ℝ) - ∑ j, w189011 (X₁ 0) (b 0 j) ≤ φ x + C.v867252 δ φ X := by
    linarith [w571516, w800715, hcmp, h2]
  linarith [hS, w383438, w101121, w423364, w548040, hfin]

end w439130.w772194

import P.M98322
import P.M50942
import P.M39666
import P.M11782
import P.M64129

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747

open w439130.w772194.w648255 (w142022 w211992)
open w439130.w772194.w055871 (w225626 w034216 w225794 w189534 w993331
  w018703)
open w439130.w772194.w698217 (w605034)
open w439130.w772194.v795747.w570096 (w862229 w435925 w934557 w647908
  w606982)

theorem w871318 : w650673 := by
  intro _ w713519 w501723 w740395 w912555 w746598 w840907 w254772 w819823 w208019 w864562 w977455 w693085 N n C δ φ hδ hsup
  have hφ : v935088 φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := w864562 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  have w195538 : A₀ ≤ max A₀ 0 := le_max_left _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨w599387, w536135⟩ := w912555 N n C.toCone T
  obtain ⟨w062698, w351038⟩ := w208019 N n C.toPair (max T w599387)
  obtain ⟨w253276, w137398⟩ := hA₀ w062698
  obtain ⟨ρ, hρ, w517110, hT₄⟩ := w977455 N n C.toPair (max w062698 w253276)
  obtain ⟨w259427, w120139⟩ := w840907 N (max (max w599387 (N * w599387)) w517110)
  set w138478 := max (max (max w599387 w062698) w517110) w259427 with w318454
  have w576119 : w599387 ≤ w138478 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have w033090 : w062698 ≤ w138478 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have w588631 : w517110 ≤ w138478 := le_trans (le_max_right _ _) (le_max_left _ _)
  have w661456 : w259427 ≤ w138478 := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with w539508
  have w018422 : 0 < η' := by positivity
  have w000881 := ((w693085 N n C δ φ ρ w138478 hφ hρ η' w018422).and (w746598 N n C.toCone ρ w138478 hρ η' w018422)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, w036893⟩, hs⟩ := w000881.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X c L B M v w327966 w983376 hadm hvol hmax
  obtain ⟨w009972, M', w604525, w203289, w825584, w841737⟩ := w536135 X B M w983376
  set X₁ : ℂ → v506607 N := fun z => exp (w009972 z) • X z with hX₁
  obtain ⟨L', hL'⟩ := w351038 X c L w009972 B M B M' (w862229 w327966 (le_max_left _ _)) w604525
    (w034216 w983376 (le_max_left _ _)) (w034216 w203289 (le_max_right _ _))
  have w093696 : AnalyticOnNhd ℂ X (closedBall 0 1) := w983376.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738 := fun z hz => (w983376.1 z hz).1.1
  have w242327 : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := w203289.2.1.1
  have w046953 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.w715738 := fun z hz => (w203289.1 z hz).1.1
  obtain ⟨w930135, w787098, w385328⟩ := w570096.w266769 w819823 w501723 w740395 w254772 C (δ := δ) hφ w093696
    (e := fun z => exp (w009972 z)) (fun z hz => (w604525 z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC hadm.1.2
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have w862945 : C.v732368 x X₁ := w930135 x ⟨c₀, hc₀⟩
  have w991495 : ∀ z ∈ ball (0 : ℂ) 1, X₁ z ∈ C.v668078 := w862945.1.2
  have w340913 : C.w464261 δ φ ε X ≤ C.w464261 δ φ ε X₁ := by
    simp only [w109341.w464261]
    have h3 : w189011 (X₁ 0) (deriv X₁ 0) = w189011 (X 0) (deriv X 0) := w385328
    have h2 : C.v867252 δ φ X₁ = C.v867252 δ φ X := w787098
    rw [h3, h2]
    nlinarith [w841737, hε]
  have w388882 : ∀ Y, C.v732368 x Y → C.w464261 δ φ ε Y ≤ C.w464261 δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, w224255, w577920, w418262, hbF⟩ := w137398 X₁ c L' hL' w825584
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := w224255.1
  have hbja : ∀ j, AnalyticOnNhd ℂ (fun z => b z j) (closedBall 0 1) := fun j z hz =>
    analyticAt_pi_iff.1 (hba z hz) j
  set w : Fin n → ℂ → v506607 N := fun j z => v279246 C.field (X₁ z) (b z j) with hw
  have hwa : ∀ j, AnalyticOnNhd ℂ (w j) (closedBall 0 1) := fun j => w934557 C.field w242327 (hbja j)
  have w779601 : ∀ y : v506607 N, y ≠ 0 → ∀ V, 0 ≤ w189011 y V := fun y hy V => ((w501723 N 0).2 y hy).2 V |>.2.1
  have w725782 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (w046953 z hz).1
  have w783849 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have w419000 : ∀ j, w646351 w517110 (fun z => z • w j z) ∧ ∃ Y, C.w505523 ρ w517110 X₁ (fun z => z • w j z) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.v668078 → Y t z ∈ C.v668078 := fun j =>
    hT₄ X₁ c L' (fun z => b z j) (w862229 hL' (le_max_left _ _))
      (w225626 (w435925 w224255 j) (le_max_right _ _))
  have w221249 : ∀ j, w646351 w517110 (fun z => z • w j z) := fun j => (w419000 j).1
  have w090620 := fun j => (w419000 j).2
  choose Y hY w413901 using w090620
  have w165578 : ∀ j, deriv (fun z => z • w j z) 0 = w j 0 := fun j =>
    w647908 ((hwa j 0 w783849).differentiableAt)
  have w108896 : ∀ j, C.w505523 ρ w138478 X₁ (fun z => z • w j z) (Y j) := fun j => w225794 (hY j) w588631
  have hVx : ∀ j, w646351 w138478 (fun z => z • w j z) := fun j => w225626 (w221249 j) w588631
  have w366659 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ max (max w599387 (N * w599387)) w517110 * ‖X₁ z‖ := fun z hz =>
    (w189534 w203289 z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
  have w452258 : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ w259427 ∧
      w521612 X₁ (fun z => z • w j z) a ≤
        (∫ z in ball (0 : ℂ) 1, w292380 (fun t => w189011 (X₁ t) (t • w j t)) z 1) + 2 * max A₀ 0 * w075430 X₁ := by
    intro j
    refine w120139 X₁ (fun z => z • w j z) (max A₀ 0)
      (w225626 w203289.2.1 ((le_max_left _ _).trans (le_max_left _ _))) (w225626 (w221249 j) (le_max_right _ _))
      w366659 ?_
    intro z hz
    refine ⟨w825584 z hz, ?_⟩
    have w922698 : ‖z‖ = 1 := by simpa using hz
    have w100591 := sphere_subset_closedBall hz
    rw [w211992, w922698, one_pow, one_mul]
    refine le_trans ?_ ((w418262 z hz).2.1.trans w195538)
    exact Finset.single_le_sum (f := fun j => w189011 (X₁ z) (w j z)) (fun i _ => w779601 _ (w725782 z w100591) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using w452258
  have w424931 : ∀ j, w189011 (X₁ 0) (w j 0) ≤ Real.circleAverage (fun z => C.v489398 δ φ (X₁ z) (z • w j z)) 0 1 +
      2 * η' + ε * (w521612 X₁ (fun z => z • w j z) (a j) + η') := by
    intro j
    obtain ⟨w906234, w970366⟩ := hsC X₁ c L' _ (Y j) (w862229 hL' w033090) (hVx j) (w108896 j)
    obtain ⟨heI, w703266⟩ := w036893 X₁ B M' _ (Y j) (a j) (w034216 w203289 w576119) (hVx j) (w108896 j) (ha₁ j)
      ((ha₂ j).trans w661456)
    have key := w142022 (y := X₁ 0) (W := deriv X₁ 0) (U := w j 0) (G := C.w464261 δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le w906234 heI ?_ w970366 w703266
    · simp only [w109341.w464261] at key
      have w344415 : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (w189011 (X₁ 0) (w j 0) - (Real.circleAverage (fun z => C.v489398 δ φ (X₁ z) (z • w j z)) 0 1 +
          2 * η' + ε * (w521612 X₁ (fun z => z • w j z) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have w537519 : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨w817816, w299347, w597482, w948063⟩ := w018703 (w108896 j) w537519
    obtain ⟨w922698, hz2, hz3⟩ := w570096.w266769 w819823 w501723 w740395 w254772 C (δ := δ) hφ w817816
      (e := fun z => exp (-t * a j z)) (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp)
      (fun z _ => Complex.exp_ne_zero _) w299347
      (fun z hz => w413901 j t w537519 z (ball_subset_closedBall hz) (w991495 z hz))
    have w038462 := w922698 x ⟨exp (w009972 0) * c₀, by rw [w597482]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := w388882 _ w038462
    simp only [w109341.w464261] at hg
    have e2 : C.v867252 δ φ (fun z => exp (-t * a j z) • Y j t z) = C.v867252 δ φ (Y j t) := hz2
    have w694113 : w189011 ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        w189011 (X₁ 0) (deriv X₁ 0 + t • w j 0) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, w597482, w948063,
        w165578 j]
    rw [e2, w694113] at hg
    simpa [w109341.w464261] using hg
  have w383438 := w570096.w989208 w819823 C (δ := δ) hφ w242327 (b := fun z j => w j z)
    (fun z hz => analyticAt_pi_iff.2 fun j => hwa j z hz) w046953 (fun z hz => (w418262 z hz).1)
  have w400209 := w993331 X₁
  have w974015 : ∑ j, w521612 X₁ (fun z => z • w j z) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + w075430 X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hF : ∑ j, ∫ z in ball (0 : ℂ) 1, w292380 (fun t => w189011 (X₁ t) (t • w j t)) z 1 ≤ A₀ * (1 + w075430 X₁) :=
      hbF
    nlinarith [mul_le_mul_of_nonneg_right w195538 (by linarith : (0:ℝ) ≤ 1 + w075430 X₁), mul_nonneg hA₁ w400209]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => w424931 j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.v489398 δ φ (X₁ z) (z • w j z)) 0 1 + 2 * η' +
      ε * (w521612 X₁ (fun z => z • w j z) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.v489398 δ φ (X₁ z) (z • w j z)) 0 1 +
        ε * ∑ j, w521612 X₁ (fun z => z • w j z) (a j) + n * ((2 + ε) * η') := by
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
  have w055743 : C.v359387 (X₁ 0) (b 0) := w577920 0 w783849
  have hfr : C.w012146 (X₁ 0) (Fin.cons (X₁ 0) fun j => w j 0) :=
    ((w254772 N n C.toPair (X₁ 0) (w046953 0 w783849)).2.1 (b 0) w055743).2.1 (w991495 0 (by simp))
  have hg0 : 0 < v376252 (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → v506607 N) :=
    ((w501723 N (n + 1)).1 _).2.1.2 hfr.2.2
  have w247319 : 0 < v376252 (C.v157218 (X₁ 0) (b 0)) := ((w501723 C.P (n + 1)).1 _).2.1.2 w055743.2
  have hc : c₀ ≠ 0 := by
    rintro rfl
    exact (hXC 0 w783849).1 (by rw [hc₀, zero_smul])
  have hα : X₁ 0 = (exp (w009972 0) * c₀) • x := by simp only [X₁, hc₀, smul_smul]
  have w897460 : C.w538283 (X₁ 0) v := by
    rw [hα]; exact w606982 hvol (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have w143865 : 0 < w142498 (X₁ 0) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (w725782 0 w783849)
    unfold w142498
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X₁ 0 j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hV := w897460 (b 0)
  have w491809 : Real.log (v376252 (C.v157218 (X₁ 0) (b 0))) ≤
      v + ((n + 1) * C.k : ℕ) * Real.log (w142498 (X₁ 0)) +
        Real.log (v376252 (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → v506607 N)) := by
    have := Real.log_le_log w247319 hV
    rwa [Real.log_mul (by positivity) hg0.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at this
  have w571516 := w605034 w501723 (w725782 0 w783849) hg0
  have w800715 := w570096.w338817 w819823 C hφ w242327 hba w577920 (fun z hz => ⟨w825584 z hz, (w418262 z hz).2.2⟩)
  have hcmp := w570096.w918139 w819823 w501723 w713519 C hδ hφ w242327 w046953
  have w827762 : φ (X₁ 0) = φ x := by
    rw [hα]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.v867252 δ φ X₁ = C.v867252 δ φ X := w787098
  rw [w827762] at w800715
  have hk : ((((n + 1) * C.k : ℕ) : ℝ)) = (n + 1) * C.k := by push_cast; ring
  rw [hk] at w491809
  have hfin : (n : ℝ) - ∑ j, w189011 (X₁ 0) (w j 0) ≤ φ x + C.v867252 δ φ X + v := by
    linarith [w571516, w800715, hcmp, h2, w491809]
  linarith [hS, w383438, w101121, w423364, w548040, hfin]

end w439130.w772194.v795747

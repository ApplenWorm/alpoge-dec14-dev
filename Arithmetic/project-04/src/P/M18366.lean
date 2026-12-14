import P.M61363
import P.M08327
import P.M93916
import P.M54121

noncomputable section

namespace w439130.w772194

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

private abbrev w414506 (n : ℕ) : Type := Fin n ⊕ Unit ⊕ Fin n × Fin n

private def w818079 (n k : ℕ) : ContDiffBump (0 : v506607 n) where
  rIn := 1 / (k + 2)
  rOut := 2 / (k + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

private def w514096 {n : ℕ} (k : ℕ) (f : v506607 n → ℂ) : v506607 n → ℂ :=
  (w818079 n k).normed volume ⋆[lsmul ℝ ℝ, volume] f

private lemma w682424 {n : ℕ} (k : ℕ) : (w818079 n k).rOut ≤ 1 := by
  show 2 / ((k : ℝ) + 2) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma w070391 {n : ℕ} (k : ℕ) (t : v506607 n) (ht : 1 ≤ ‖t‖) :
    (w818079 n k).normed volume t = 0 := by
  have h : t ∉ Function.support ((w818079 n k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt]
    exact (w682424 k).trans ht
  simpa using h

private lemma w781783 {n : ℕ} {f : v506607 n → ℂ} {R : ℝ} (hf : ∀ x : v506607 n, R < ‖x‖ → f x = 0)
    (k : ℕ) (y : v506607 n) (hy : R + 1 < ‖y‖) : w514096 k f y = 0 :=
  w755814.w078758 (w070391 k) hf y hy

private lemma w974412 {n : ℕ} {f : v506607 n → ℂ} {R : ℝ} (hf : ∀ x : v506607 n, R < ‖x‖ → f x = 0)
    (hl : LocallyIntegrable f volume) (k : ℕ) : w553128 univ (w514096 k f) := by
  refine ⟨w755814.w057353 ((w818079 n k).contDiff_normed (μ := volume))
    ((w818079 n k).hasCompactSupport_normed (μ := volume)) hl, ?_, subset_univ _⟩
  refine HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => ?_
  exact w781783 hf k y (by simpa using hy)

private lemma w820373 {n : ℕ} {f : v506607 n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm (fun y => w514096 k f y - f y) 2 volume) atTop (𝓝 0) := by
  refine w212213.w054811 (K := 2) ?_ (fun k => ?_) hf
  · have : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact this
  · show 2 / ((k : ℝ) + 2) ≤ 2 * (1 / ((k : ℝ) + 2))
    rw [mul_one_div]

private lemma w658208 {n : ℕ} {α : Fin n → v506607 n → ℂ} {β : v506607 n → ℂ}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, w553128 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * v809484 θ y (w984732 j))
    (k : ℕ) (y : v506607 n) : ∑ j, v809484 (w514096 k (α j)) y (w984732 j) = w514096 k β y := by
  have hθ := w755814.w850269 ((w818079 n k).contDiff_normed (μ := volume))
    ((w818079 n k).hasCompactSupport_normed (μ := volume)) y
  simp only [w514096, w755814.w541798 ((w818079 n k).contDiff_normed (μ := volume))
    ((w818079 n k).hasCompactSupport_normed (μ := volume)) (hα _), w755814.w323280,
    hw _ hθ]
  rw [integral_finsetSum _ fun j _ => w755814.w066299 (hα j) hθ _,
    Finset.sum_neg_distrib]

private lemma w221747 {n : ℕ} {α : Fin n → v506607 n → ℂ} {g : v506607 n → ℂ} {j l : Fin n}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, w553128 univ θ → ∫ y, g y * θ y = -∫ y, (α l y * w117638 θ y (w984732 j) - α j y * w117638 θ y (w984732 l)))
    (k : ℕ) (y : v506607 n) :
    w117638 (w514096 k (α l)) y (w984732 j) - w117638 (w514096 k (α j)) y (w984732 l) = w514096 k g y := by
  have hθ := w755814.w850269 ((w818079 n k).contDiff_normed (μ := volume))
    ((w818079 n k).hasCompactSupport_normed (μ := volume)) y
  simp only [w514096, w755814.w989626 ((w818079 n k).contDiff_normed (μ := volume))
    ((w818079 n k).hasCompactSupport_normed (μ := volume)) (hα _), w755814.w323280,
    hw _ hθ]
  rw [integral_sub (w755814.w055938 (hα l) hθ _)
    (w755814.w055938 (hα j) hθ _)]
  ring

private lemma w934855 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : E) : |B a a - B b b| ≤ ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  have h : B a a - B b b = B (a - b) a + B b (a - b) := by simp only [map_sub, sub_apply]; ring
  rw [h]
  calc |B (a - b) a + B b (a - b)| ≤ |B (a - b) a| + |B b (a - b)| := abs_add_le _ _
    _ ≤ ‖B‖ * ‖a - b‖ * ‖a‖ + ‖B‖ * ‖b‖ * ‖a - b‖ := by
        gcongr
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
    _ = ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma w890800 (p q : ℂ) : |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := by
  have h : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ + ‖q‖)]
  gcongr
  exact abs_norm_sub_norm_le p q

private def w553357 {n : ℕ} (φ : v506607 n → ℝ) (y : v506607 n) (w : w414506 n → ℂ) : ℝ :=
  w292380 φ y (fun j => w (Sum.inl j)) * Real.exp (-φ y)

private def w354570 {n : ℕ} (φ : v506607 n → ℝ) (y : v506607 n) (w : w414506 n → ℂ) : ℝ :=
  (‖w (Sum.inr (Sum.inl ())) - ∑ j, v809484 (fun z => (φ z : ℂ)) y (w984732 j) * w (Sum.inl j)‖ ^ 2 +
    (∑ j, ∑ l, ‖w (Sum.inr (Sum.inr (j, l)))‖ ^ 2) / 2) * Real.exp (-φ y)

private def v932612 {n : ℕ} (α : Fin n → v506607 n → ℂ) (β : v506607 n → ℂ) (γ : Fin n → Fin n → v506607 n → ℂ)
    (y : v506607 n) : w414506 n → ℂ :=
  Sum.elim (fun j => α j y) (Sum.elim (fun _ => β y) (fun p => γ p.1 p.2 y))

private lemma w481296 {n : ℕ} (f : v506607 n → ℝ) (y a b : v506607 n) :
    |w292380 f y a - w292380 f y b| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set B := fderiv ℝ (fderiv ℝ f) y
  have hI : ∀ x : v506607 n, ‖I • x‖ = ‖x‖ := fun x => by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := w934855 B a b
  have h2 := w934855 B (I • a) (I • b)
  rw [← smul_sub, hI, hI, hI] at h2
  have h : w292380 f y a - w292380 f y b = ((B a a - B b b) + (B (I • a) (I • a) - B (I • b) (I • b))) / 4 := by
    simp only [w292380, B]; ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |B a a - B b b + (B (I • a) (I • a) - B (I • b) (I • b))| / 4
      ≤ (|B a a - B b b| + |B (I • a) (I • a) - B (I • b) (I • b)|) / 4 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) + ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖))) / 4 := by gcongr
    _ = ‖B‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma w217789 {n : ℕ} (w : w414506 n → ℂ) : ‖fun j => w (Sum.inl j)‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j => norm_le_pi_norm w (Sum.inl j)

private lemma w580668 {n : ℕ} (d : Fin n → ℂ) (w : w414506 n → ℂ) :
    ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖ ≤ (1 + ∑ j, ‖d j‖) * ‖w‖ := by
  calc ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖
      ≤ ‖w (Sum.inr (Sum.inl ()))‖ + ∑ j, ‖d j‖ * ‖w (Sum.inl j)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        simp only [norm_mul, le_refl]
    _ ≤ ‖w‖ + ∑ j, ‖d j‖ * ‖w‖ := by
        gcongr with j
        · exact norm_le_pi_norm w _
        · exact norm_le_pi_norm w _
    _ = (1 + ∑ j, ‖d j‖) * ‖w‖ := by rw [← Finset.sum_mul]; ring

private lemma w605734 {n : ℕ} (φ : v506607 n → ℝ) (y : v506607 n) (a b : w414506 n → ℂ) :
    |w354570 φ y a - w354570 φ y b| ≤ ((1 + ∑ j, ‖v809484 (fun z => (φ z : ℂ)) y (w984732 j)‖) ^ 2 +
      (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set d : Fin n → ℂ := fun j => v809484 (fun z => (φ z : ℂ)) y (w984732 j)
  set S := ∑ j, ‖d j‖
  set L : (w414506 n → ℂ) → ℂ := fun w => w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)
  have hL : L a - L b = L (a - b) := by
    simp only [L, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hX : |‖L a‖ ^ 2 - ‖L b‖ ^ 2| ≤ (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (w890800 _ _).trans ?_
    rw [hL]
    calc ‖L (a - b)‖ * (‖L a‖ + ‖L b‖) ≤ ((1 + S) * ‖a - b‖) * ((1 + S) * ‖a‖ + (1 + S) * ‖b‖) := by
          gcongr
          · exact w580668 d _
          · exact w580668 d _
          · exact w580668 d _
      _ = (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
  have hY : |∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)| ≤
      (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)|
        ≤ ∑ j : Fin n, ∑ l : Fin n, ‖a - b‖ * (‖a‖ + ‖b‖) := by
          gcongr with j
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          refine (w890800 _ _).trans ?_
          gcongr
          · exact norm_le_pi_norm (a - b) _
          · exact norm_le_pi_norm a _
          · exact norm_le_pi_norm b _
      _ = (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by simp [Finset.sum_const]; ring
  have h : w354570 φ y a - w354570 φ y b = ((‖L a‖ ^ 2 - ‖L b‖ ^ 2) +
      (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2) *
        Real.exp (-φ y) := by
    simp only [w354570, L, d, Finset.sum_sub_distrib]; ring
  rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hp : 0 ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by positivity
  calc |‖L a‖ ^ 2 - ‖L b‖ ^ 2 + (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 -
        ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2| * Real.exp (-φ y)
      ≤ ((1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) + (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) / 2) *
          Real.exp (-φ y) := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add hX ?_)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
    _ = ((1 + S) ^ 2 + (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma w497690 {n : ℕ} (φ : v506607 n → ℝ) (y : v506607 n) : w553357 φ y 0 = 0 := by
  have h : (fun j : Fin n => (0 : w414506 n → ℂ) (Sum.inl j)) = 0 := rfl
  simp only [w553357, h, w292380, smul_zero, map_zero, add_zero, zero_div, zero_mul]

private lemma w244905 {n : ℕ} (φ : v506607 n → ℝ) (y : v506607 n) : w354570 φ y 0 = 0 := by
  simp [w354570]

theorem w004995 : w497150 := by
  intro _ w572827 n φ α β γ R hφ hα hβ hγ hsupp w492371
  have w237843 : ∀ j, LocallyIntegrable (α j) volume := fun j => (hα j).locallyIntegrable (by norm_num)
  have w061750 : LocallyIntegrable β volume := hβ.locallyIntegrable (by norm_num)
  have w718564 : ∀ j l, LocallyIntegrable (γ j l) volume := fun j l => (hγ j l).locallyIntegrable (by norm_num)
  have w419629 : ∀ x : v506607 n, R < ‖x‖ → β x = 0 := fun x hx => (hsupp x hx).1
  have w327511 : ∀ j, ∀ x : v506607 n, R < ‖x‖ → α j x = 0 := fun j x hx => ((hsupp x hx).2 j).1
  have w633954 : ∀ j l, ∀ x : v506607 n, R < ‖x‖ → γ j l x = 0 := fun j l x hx => ((hsupp x hx).2 j).2 l
  set u : ℕ → v506607 n → w414506 n → ℂ := fun k =>
    v932612 (fun j => w514096 k (α j)) (w514096 k β) (fun j l => w514096 k (γ j l))
  set v : v506607 n → w414506 n → ℂ := v932612 α β γ
  have hk : ∀ k, ∫ y, w553357 φ y (u k y) ≤ ∫ y, w354570 φ y (u k y) := by
    intro k
    have h := w572827 n φ (fun j => w514096 k (α j)) hφ (fun j => w974412 (w327511 j) (w237843 j) k)
    have hd : ∀ j l y, w117638 (w514096 k (α l)) y (w984732 j) - w117638 (w514096 k (α j)) y (w984732 l) =
        w514096 k (γ j l) y := fun j l y => w221747 w237843 (fun θ hθ => (w492371 θ hθ).2 j l) k y
    have hs : ∀ y, ∑ j, v809484 (w514096 k (α j)) y (w984732 j) = w514096 k β y :=
      w658208 w237843 (fun θ hθ => (w492371 θ hθ).1) k
    simp only [Finset.sum_sub_distrib, hs, hd] at h
    exact h
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hφc : Continuous (fderiv ℝ (fun z => (φ z : ℂ))) :=
    (ofRealCLM.contDiff.comp hφ).continuous_fderiv (by simp)
  have hdc : ∀ j, Continuous fun y => v809484 (fun z => (φ z : ℂ)) y (w984732 j) := fun j => by
    unfold v809484; fun_prop
  set K : Set (v506607 n) := closedBall 0 (R + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (R + 1)
  have w018247 := hφ.continuous
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y)) (by fun_prop)
  obtain ⟨N, hN⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ((1 + ∑ j, ‖v809484 (fun z => (φ z : ℂ)) y (w984732 j)‖) ^ 2 + (n : ℝ) * n / 2) *
      Real.exp (-φ y)) (by fun_prop)
  have w494513 : ∀ k, ∀ y ∉ K, u k y = 0 := fun k y hy => by
    have hy' : R + 1 < ‖y‖ := by simpa [K] using hy
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact w781783 (w327511 j) k y hy'
    · exact w781783 w419629 k y hy'
    · exact w781783 (w633954 j l) k y hy'
  have w118537 : ∀ y ∉ K, v y = 0 := fun y hy => by
    have hy' : R < ‖y‖ := by have : R + 1 < ‖y‖ := by simpa [K] using hy
                             linarith
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact w327511 j y hy'
    · exact w419629 y hy'
    · exact w633954 j l y hy'
  have hu : ∀ k i, MemLp (fun y => u k y i) 2 := fun k i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact w212213.w375457 _ (hα j)
    · exact w212213.w375457 _ hβ
    · exact w212213.w375457 _ (hγ j l)
  have w573381 : ∀ i, MemLp (fun y => v y i) 2 := fun i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact hα j
    · exact hβ
    · exact hγ j l
  have hlim : ∀ i, Tendsto (fun k => eLpNorm (fun y => u k y i - v y i) 2 volume) atTop (𝓝 0) := by
    intro i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact w820373 (hα j)
    · exact w820373 hβ
    · exact w820373 (hγ j l)
  have hL : Tendsto (fun k => ∫ y, w553357 φ y (u k y)) atTop (𝓝 (∫ y, w553357 φ y (v y))) := by
    refine w159512.w867081 _ ?_ K (M / 2) (fun y hy a b => ?_)
      (w497690 φ) hu w573381 w494513 w118537 hlim
    · unfold w553357 w292380; fun_prop
    · have hB := hM y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      simp only [w553357]
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |w292380 φ y (fun j => a (Sum.inl j)) - w292380 φ y (fun j => b (Sum.inl j))| * Real.exp (-φ y)
          ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖(fun j => a (Sum.inl j)) - fun j => b (Sum.inl j)‖ *
              (‖fun j => a (Sum.inl j)‖ + ‖fun j => b (Sum.inl j)‖)) * Real.exp (-φ y) := by
            gcongr; exact w481296 φ y _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) * Real.exp (-φ y) := by
            gcongr
            · exact w217789 (a - b)
            · exact w217789 a
            · exact w217789 b
        _ = ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y) / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
        _ ≤ M / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by gcongr
  have hR : Tendsto (fun k => ∫ y, w354570 φ y (u k y)) atTop (𝓝 (∫ y, w354570 φ y (v y))) := by
    refine w159512.w867081 _ ?_ K N (fun y hy a b => ?_)
      (w244905 φ) hu w573381 w494513 w118537 hlim
    · have := hdc; unfold w354570; fun_prop
    · refine (w605734 φ y a b).trans ?_
      have hB := hN y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      gcongr
  exact le_of_tendsto_of_tendsto' hL hR hk

end w439130.w772194

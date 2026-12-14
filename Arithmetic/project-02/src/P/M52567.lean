import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w723995

open w772194 (v506607 w142498)
open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

theorem w876385 {n : ℕ} (z : v506607 (n + 1)) :
    w142498 z = ‖z 0‖ ^ 2 + w142498 (Fin.tail z : v506607 n) := by
  simp [w142498, Fin.sum_univ_succ, Fin.tail]

theorem w038679 {n : ℕ} (a : v506607 (n + 1)) : Continuous (w282760 a) := by
  unfold w282760; fun_prop

theorem w090054 {n : ℕ} (a z : v506607 (n + 1)) : AnalyticAt ℂ (w282760 a) z := by
  have hp : ∀ i : Fin (n + 1), AnalyticAt ℂ (fun w : v506607 (n + 1) => w i) z := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hs : AnalyticAt ℂ (fun w : v506607 (n + 1) => ∑ i : Fin n, a i.succ * w i.succ) z := by
    have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) (Finset.univ : Finset (Fin n))
      (f := fun i (w : v506607 (n + 1)) => a i.succ * w i.succ)
      (fun i _ => analyticAt_const.mul (hp i.succ))
    convert this using 1
    ext w; simp
  exact (hp 0).sub (analyticAt_const.add hs)

theorem w757113 {n : ℕ} (a z : v506607 (n + 1)) :
    ‖w282760 a z‖ ^ 2 ≤ (1 + w142498 a) * (1 + w142498 z) := by
  rw [w876385 a, w876385 z]
  set p := ‖a 0‖
  set q := ‖z 0‖
  set S := ∑ i : Fin n, ‖a i.succ‖ * ‖z i.succ‖
  set A := w142498 (Fin.tail a : v506607 n)
  set Z := w142498 (Fin.tail z : v506607 n)
  have hA : A = ∑ i : Fin n, ‖a i.succ‖ ^ 2 := rfl
  have w512847 : Z = ∑ i : Fin n, ‖z i.succ‖ ^ 2 := rfl
  have hT : ‖w282760 a z‖ ≤ q + p + S := by
    unfold w282760
    calc ‖z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)‖
        ≤ ‖z 0‖ + ‖a 0 + ∑ i : Fin n, a i.succ * z i.succ‖ := norm_sub_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ‖∑ i : Fin n, a i.succ * z i.succ‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ * z i.succ‖) := by
          gcongr; exact norm_sum_le _ _
      _ = q + p + S := by simp [S]; ring
  have hCS : S ^ 2 ≤ A * Z := by
    rw [hA, w512847]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have w671926 : 0 ≤ A := by rw [hA]; positivity
  have w019127 : 0 ≤ Z := by rw [w512847]; positivity
  have hS0 : 0 ≤ S := by positivity
  have hp0 : 0 ≤ p := norm_nonneg _
  have w190203 : 0 ≤ q := norm_nonneg _
  set w975141 := Real.sqrt A
  set sZ := Real.sqrt Z
  have hsA : w975141 ^ 2 = A := Real.sq_sqrt w671926
  have w862527 : sZ ^ 2 = Z := Real.sq_sqrt w019127
  have w120409 : 0 ≤ w975141 := Real.sqrt_nonneg _
  have w556619 : 0 ≤ sZ := Real.sqrt_nonneg _
  have hS : S ≤ w975141 * sZ := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, hsA, w862527]; exact hCS
  have h1 : ‖w282760 a z‖ ^ 2 ≤ (q + p + w975141 * sZ) ^ 2 := by
    have := norm_nonneg (w282760 a z)
    gcongr
    linarith
  rw [← hsA, ← w862527]
  nlinarith [sq_nonneg (1 - p * q), sq_nonneg (sZ - w975141 * q), sq_nonneg (p * sZ - w975141)]

theorem w952545 {n : ℕ} (a z : v506607 (n + 1)) : w282760 a z = 0 ↔ v602423 a (Fin.tail z) = z := by
  unfold w282760 v602423
  constructor
  · intro h
    rw [sub_eq_zero] at h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h, Fin.tail]
    · simp [Fin.tail]
  · intro h
    have h0 := congrFun h 0
    simp only [Fin.cons_zero] at h0
    rw [← h0]
    simp [Fin.tail]

theorem w163105 {n : ℕ} (a : v506607 (n + 1)) : Differentiable ℂ (v602423 a) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [v602423, Fin.cons_zero]; fun_prop
  · simp only [v602423, Fin.cons_succ]; fun_prop

theorem w879592 (c : ℂ) (ε : ℝ) :
    volume (ball c ε) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) := by
  rcases le_or_gt ε 0 with h | h
  · rw [ball_eq_empty.2 h, measure_empty]; exact zero_le
  · apply le_of_eq
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow h.le,
      mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem w234376 {n : ℕ} (a : v506607 (n + 1)) (G : v506607 n → ℝ≥0∞) (ε : ℝ) :
    ∫⁻ z in {z | ‖w282760 a z‖ < ε}, G (Fin.tail z) ≤
      ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η := by
  set c : v506607 n → ℂ := fun η => a 0 + ∑ i : Fin n, a i.succ * η i with hc
  have hmeas : MeasurableSet {z : v506607 (n + 1) | ‖w282760 a z‖ < ε} :=
    (isOpen_lt (w038679 a).norm continuous_const).measurableSet
  rw [← lintegral_indicator hmeas]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0
  let f : ℂ × v506607 n → ℝ≥0∞ := fun p => (ball (c p.2) ε).indicator (fun _ => G p.2) p.1
  have hf : (fun z => {z | ‖w282760 a z‖ < ε}.indicator (fun z => G (Fin.tail z)) z) =
      fun z => f (e z) := by
    funext z
    have he : e z = (z 0, Fin.tail z) := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [he]
    simp only [f, Set.indicator, Set.mem_ofPred_eq, mem_ball, dist_eq_norm, w282760, hc, Fin.tail]
    split_ifs <;> rfl
  rw [hf, hmp.lintegral_comp_emb e.measurableEmbedding f, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  have w660186 : ∀ η : v506607 n,
      ∫⁻ w : ℂ, f (η, w).swap ≤ G η * ENNReal.ofReal (Real.pi * ε ^ 2) := by
    intro η
    simp only [f, Prod.swap]
    rw [lintegral_indicator_const measurableSet_ball]
    gcongr
    exact w879592 _ _
  refine (lintegral_mono w660186).trans (le_of_eq ?_)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

end w723995

theorem w723995 : w769482 := by
  intro n a
  exact ⟨fun z => ⟨w723995.w090054 a z, w723995.w757113 a z,
    w723995.w952545 a z, w723995.w876385 z⟩, w723995.w163105 a,
    fun G ε => w723995.w234376 a G ε⟩

end w439130.w705092.v651840

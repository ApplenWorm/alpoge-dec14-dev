import P.M89658
import P.M40766
import P.M03897
import P.M17587

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171 w544844 w660530)
open w439130.G (w036615 w536022)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem w853889 {n : ℕ} {dep : ι → ℕ} (w578199 : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : w036615 dep → ℝ≥0) (β : w036615 dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ v376252 (w536022 dep) n κ x y := by
      unfold v376252
      split_ifs <;> positivity
    positivity
  have hj : G.w036615.v879376 β < n := G.w838611 w578199 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n κ x y * G.wt dep s t y := by
    intro b u hu w108786
    set x₀ : w536022 dep × Fin n := ((β, b), ⟨G.w036615.v879376 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, w108786]
    have hg : v376252 (w536022 dep) n κ x₀ x₀ = ((G.w036615.v879376 β : ℕ) + 1) * κ := by
      simp [v376252, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.w036615.v879376 β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.w036615.v879376 β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.w036615.v879376 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.w036615.v879376 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * v376252 (w536022 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * v376252 (w536022 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            v376252 (w536022 dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem w125689 {L : Type*} [w694147 L] (w : w560912 L) (x x' : ℝ) :
    w919496.v560712 (w.step x) (w.step x') ≤ |w919496.val (w.step x) - w919496.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [w919496.w640794, w919496.w217093 (w.anti h)]
    exact le_abs_self _
  · rw [w919496.w217093 (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem w624552 : w359948 := by
  intro w520528 _ _ w831455 A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w690640, w788802, w790653, -⟩ := w439130.E.w175802.w981460
  obtain ⟨w506021, w188411⟩ := hy
  obtain ⟨w040182, w795580⟩ := (w831455 K hK).step c y l w506021
  have w605702 := hK.w885716
  refine ⟨w040182, ?_, ?_⟩
  · have w715732 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.w189020 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.w144903.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (w520528 K.S).mono w188411 (by push_cast; nlinarith [hK.w837146]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have w745764 : w395727 ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E w745764
  have hU : w369767 (fun ω α => E α ω) := hE.1
  have w513829 := (K.S.cont P hP).w515110
  set w := K.S.v749107 (w346892 K dep z) (G.wt dep s t) P E with w381514
  have w387345 : K.S.v749107 (w346892 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    w513829.smul E _ _ _ hU hF
  have w128625 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with w132041
  have hd : dist (A.w420401 P y') w ≤ K.w485201 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ w128625.ne' w).symm
    rw [w132041, v166225.w817772, hw', ← w387345, w903466.v039638]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.w420401 P y) (K.S.v749107 (w346892 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.w485201 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.w485201 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.v008408 = ProbabilityTheory.gaussianReal 0 (w225675 w ^ 2).toNNReal :=
    w513829.normal E _ _ hU hF
  set v : ℝ≥0 := (w225675 w ^ 2).toNNReal with w826706
  have w573381 : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have w156420 : w225675 w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← w903466.w206583]
      exact w513829.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := w853889 (fun l => (hS.w559634 l).2) K.S.κ K.S.w963999 s t β hβ
    rw [w826706, Real.coe_toNNReal _ (sq_nonneg _), w156420]
    obtain ⟨w456038, -⟩ := hK.w927159
    linarith
  have w961853 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) w573381
  have w598398 : 0 < v := by exact_mod_cast w961853
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul w961853.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have w227713 : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul w961853.le]
    exact hsq
  have w424931 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [w132041, w560912.w927538 (inv_ne_zero w128625.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.w317451 35
  have hR := w790653 _ (A.w420401 P y') w v (K.w485201 52) (K.w485201 35) ((l : ℝ) / N) w598398 hr hnorm hd
  rw [v166225.w345391, w424931] at hR
  have hshift : w919496.v560712 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (w125689 w _ _).trans ?_
    rw [w788802 _ w v w598398 hnorm, w788802 _ w v w598398 hnorm]
    refine (w690640 _ _ _ (Real.sqrt_pos.2 w961853)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) w605702]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl w605702.le]
  have w502249 : K.w485201 52 / K.w485201 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.w654653 17).ne',
      ← hK.w576254 (a := 17) (i := 35) (j := 52) rfl]
    ring
  have w886000 : 2 * (K.w485201 52 / K.w485201 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [w502249, div_pow, one_pow, ← pow_mul]
    ring
  have w062432 : 2 * K.w485201 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) w227713) (hK.w654653 35)]
    have h1 := hK.w576254 (a := 35) (i := 0) (j := 35) rfl
    rw [v479324.w306008.w962076] at h1
    linarith
  have w740289 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.w654653 32
    have w178095 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have w736609 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have w376242 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.w311877 hK.w311877 (by norm_num) hK.w955518.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have w853793 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul w376242 hK.w311877 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [w178095, w736609, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) w376242
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) w853793
    linarith
  change w919496.v560712 (A.v040221 P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc w919496.v560712 (A.v040221 P (y.step l)) (w.step b)
      ≤ w919496.v560712 (A.v040221 P (y.step l)) (w.step ((l : ℝ) / N)) +
          w919496.v560712 (w.step ((l : ℝ) / N)) (w.step b) :=
        w919496.w654087 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end w439130.w906888.w682013.v992012

import P.M74246
import P.M66878
import P.M17587

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w248459 (hH : w525532) {dep : ι → ℕ} (N : ℕ) [NeZero N] (z : ι → ℤ) (F : w536022 dep → v936915)
    (E : w536022 dep → w131897 → ZMod N) (p : ℝ) (hE : w395727 N F E p) :
    w395727 N (G.v099498 dep z F) (fun α ω => G.w182713 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α) p :=
  hH N F E p (G.v099498 dep z F) (G.w182713 fun l => (z l : ZMod N)) hE (G.w855414 _) fun ω => by
    funext ⟨β, b⟩
    cases b <;> simp [G.w182713, G.v099498]

theorem w550092 {dep : ι → ℕ} {N q : ℕ} (hq : IsUnit (q : ZMod N)) (w892880 : ι → ℕ) (z : ι → ℤ)
    (E : w536022 dep → w131897 → ZMod N) :
    w565990 q w892880 z E = fun α ω => ((if α.2 then hq.unit ^ w892880 (G.w036615.v153197 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
      G.w182713 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [w565990, G.w182713, G.v099498]

theorem w853889 {n : ℕ} {dep : ι → ℕ} (w578199 : ∀ l, dep l ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (s t : w036615 dep → ℝ≥0) (β : w036615 dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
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
    calc κ / 4 ≤ (u : ℝ) * (((G.w036615.v879376 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.w036615.v879376 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.w036615.v879376 β : ℕ))])
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * v376252 (w536022 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * v376252 (w536022 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n κ x y *
            G.wt dep s t y) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

theorem w125689 {L : Type*} [w694147 L] (w : w560912 L) (x x' : ℝ) :
    w919496.v560712 (w.step x) (w.step x') ≤ |w919496.val (w.step x) - w919496.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [w919496.w640794, w919496.w217093 (w.anti h)]
    exact le_abs_self _
  · rw [w919496.w217093 (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem w624552 : w359948 := by
  intro w763812 w665694 w831455 w655110 A d n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := w763812.var
  obtain ⟨-, -, -, -, -, -, -, -, -, w690640, w788802, -, w751008⟩ := w763812.steps
  have hM := w831455 K hK
  have hG := w665694 K dep τ hK hS
  obtain ⟨w506021, B, hB, hT⟩ := hy
  obtain ⟨w040182, w795580⟩ := hM.step c y l w506021
  have w605702 := hK.w885716
  have hQ := hK.w955518
  unfold v235887.w059462 w143928.w953472
  refine ⟨w040182, ?_, insert a.q B, ?_, fun P hP w982678 => ?_⟩
  · have w715732 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.w189020 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.w144903.trans hK.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [hK.w284973]
  rw [Finset.mem_insert, not_or] at w982678
  refine ⟨w982678.1, fun E hE => ?_⟩
  set E' : w536022 dep → w131897 → ZMod ((P : ℕ) ^ n) := fun α ω => G.w182713 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α with w656409
  have w745764 : w395727 ((P : ℕ) ^ n) (G.v099498 dep z a.F) E' (90 * K.π) := w248459 hH _ z a.F E _ hE
  have hdy : dist (A.w420401 P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.w485201 52 :=
    hT P hP w982678.2 E' (by exact_mod_cast w745764)
  have w713276 : (a.q : ℕ) ≠ (P : ℕ) := fun e => w982678.1 (Subtype.ext e.symm)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 w713276))
  have w062544 : w369767 fun ω α => w565990 (a.q : ℕ) a.w892880 z E α ω := (w655110 _ _ a.w892880 z E hq).1 hE.1
  have hunit : K.S.ζ P (w565990 (a.q : ℕ) a.w892880 z E) (G.wt dep s t) = K.S.ζ P E' (G.wt dep s t) := by
    rw [w550092 hq]
    exact K.S.unit P hP E' _ _ w745764.1
  set w := K.S.ζ' P (w565990 (a.q : ℕ) a.w892880 z E) (G.wt dep s t) with w381514
  have w752278 : dist w (K.S.ζ P E' (G.wt dep s t)) ≤ K.S.w417174 * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.S.w305471 P hP _ _ w062544
  have w128625 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with w132041
  have hzs : K.S.ζ P E' (G.wt dep s t) = (N : ℝ≥0)⁻¹ • K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.S.w870895 P hP).smul E' _ _ w745764.1, inv_smul_smul₀ w128625.ne']
  have w110546 : dist (A.w420401 P y') (K.S.ζ P E' (G.wt dep s t)) ≤ K.w485201 52 := by
    rw [hzs, w132041, v746865.w817772, w903466.v039638]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.w420401 P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.w485201 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.w485201 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  set e := K.w485201 52 + K.S.w417174 * ∑ x, (G.wt (n := n) dep s t x : ℝ) with w768611
  have w469865 : dist (A.w420401 P y') w ≤ e := by
    calc dist (A.w420401 P y') w ≤ dist (A.w420401 P y') (K.S.ζ P E' (G.wt dep s t)) + dist (K.S.ζ P E' (G.wt dep s t)) w :=
          dist_triangle _ _ _
      _ ≤ e := by rw [dist_comm] at w752278; linarith
  have hex := K.S.exact P hP
  have hnorm : w.v008408 = ProbabilityTheory.gaussianReal 0 (w225675 w ^ 2).toNNReal := hex.normal _ _ w062544
  set v : ℝ≥0 := (w225675 w ^ 2).toNNReal with w826706
  have w573381 : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have w156420 : w225675 w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n K.S.κ' x y * G.wt dep s t y := by
      rw [← w903466.w206583]
      exact hz.gram _ _ _ w062544
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := w853889 (fun l => (hS.w559634 l).2) K.S.κ' (K.S.w963999.trans hK.w927159.2.1) s t β hβ
    rw [w826706, Real.coe_toNNReal _ (sq_nonneg _), w156420]
    obtain ⟨w456038, w475049, -⟩ := hK.w927159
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
  have hR := w751008 A P y' w v e (K.w485201 35) ((l : ℝ) / N) w598398 hr hnorm w469865
  rw [w424931] at hR
  have hshift : w919496.v560712 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (w125689 w _ _).trans ?_
    rw [w788802 _ w v w598398 hnorm, w788802 _ w v w598398 hnorm]
    refine (w690640 _ _ _ (Real.sqrt_pos.2 w961853)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) w605702]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl w605702.le]
  have he : e ≤ 2 * K.w485201 52 := by
    have hs := (hG.w443029 1 s t hw.1).2
    have w264636 : 100 * K.w485201 60 ≤ K.w485201 52 := hK.w059576 (by norm_num)
    have w146387 := hK.w521076
    have hX : K.S.w417174 * (K.Q : ℝ) ≤ K.w485201 60 := by
      refine le_trans ?_ hK.w417174.2
      have : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK.w417174.1
    have : K.S.w417174 * ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ K.S.w417174 * (2 * K.Q) := mul_le_mul_of_nonneg_left hs hK.w417174.1
    rw [w768611]
    linarith [(hK.w317451 60).le]
  have w502249 : e / K.w485201 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (hK.w654653 17)]
    have := hK.w576254 (a := 17) (i := 35) (j := 52) rfl
    have h2 := mul_le_mul_of_nonneg_right he (hK.w654653 17).le
    linarith
  have w886000 : 2 * (e / K.w485201 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.w485201 35 := div_nonneg (le_trans dist_nonneg w469865) hr.le
    have h1 := pow_le_pow_left₀ he0 w502249 2
    have h2 : (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 := by rw [div_pow, ← pow_mul]; norm_num
    rw [h2] at h1
    have h3 : 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) := by ring
    rw [h3]
    linarith
  have w062432 : 2 * K.w485201 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) w227713) (hK.w654653 35)]
    have h1 := hK.w576254 (a := 35) (i := 0) (j := 35) rfl
    rw [v479324.w306008.w962076] at h1
    linarith
  have w740289 : 8 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.w654653 32
    have w178095 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have w736609 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have w376242 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.w311877 hK.w311877 (by norm_num) hQ.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have w853793 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul w376242 hK.w311877 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [w178095, w736609, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 8 / (K.Q : ℝ) ^ 2 ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) w376242
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) w853793
    linarith
  show w919496.v560712 (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc w919496.v560712 (A.red P (y.step l)) (w.step b)
      ≤ w919496.v560712 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) + w919496.v560712 (w.step ((l : ℝ) / N)) (w.step b) :=
        w919496.w654087 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end w439130.E.w816080

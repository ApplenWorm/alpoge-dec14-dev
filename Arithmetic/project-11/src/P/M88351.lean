import P.M60317
import P.M96521
import P.M15248
import P.M17587
import P.M48787

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w322989 {ι : Type} {dep : ι → ℕ} {N q : ℕ}
    (hq : IsUnit (q : ZMod N)) (w892880 : ι → ℕ) (z : ι → ℤ) (E : w536022 dep → w131897 → ZMod N) :
    w900112 q w892880 z E = fun α ω =>
      ((if α.2 then hq.unit ^ w892880 (G.w036615.v153197 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
        G.w182713 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [w900112, G.w182713, G.v099498]

private theorem w125689 {L : Type*} [w694147 L] (w : w560912 L) (x x' : ℝ) :
    w919496.v560712 (w.step x) (w.step x') ≤ |w919496.val (w.step x) - w919496.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [w919496.w640794, w919496.w217093 (w.anti h)]
    exact le_abs_self _
  · rw [w919496.w217093 (w.anti h), abs_sub_comm]
    exact le_abs_self _

private theorem w211400 (Q : ℝ) (hQ : 100 ≤ Q) :
    8 / Q ^ 34 + 4 / Q ^ 35 ≤ 1 / Q ^ 32 := by
  have h0 : 0 < Q := by linarith
  have w853793 : 8 * Q + 4 ≤ Q ^ 3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) h0.le]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc (8 * Q ^ 35 + Q ^ 34 * 4) * Q ^ 32 = (8 * Q + 4) * Q ^ 66 := by ring
    _ ≤ Q ^ 3 * Q ^ 66 := by gcongr
    _ = 1 * (Q ^ 34 * Q ^ 35) := by ring

namespace v235887
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ)

private theorem w853889 (hs : w554842 K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : w036615 dep → ℝ≥0} (hw : w092124 s t) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n κ x y * G.wt dep s t y :=
    fun x y => by
      have : 0 ≤ v376252 (w536022 dep) n κ x y := by unfold v376252; split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.w838611 (fun l => (hs.w036579 l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : w536022 dep × Fin n, 1 / 2 ≤ G.wt (n := n) dep s t x₀ ∧
      κ ≤ v376252 (w536022 dep) n κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ v376252 (w536022 dep) n κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [v376252]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ G.wt (n := n) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]

theorem w813096 (h : K.w919035) (hs : w554842 K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : w036615 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N) (hw : w092124 s t)
    (hy : K.w876224 (G.v099498 dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y (N * K.w717789 52) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.w122264 (y.step l) (a.w696550 z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.w014017)
      (c + 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := w776761
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w690640, w788802, -, w751008⟩ := w683092.w658903
  obtain ⟨w506021, B, hB, hT⟩ := hy
  obtain ⟨w040182, w795580⟩ := w506021.v791119 h l
  have w605702 := h.w355061
  refine ⟨w040182, ?_, insert a.q B, ?_, fun P hP w982678 => ?_⟩
  · have w715732 : (100 : ℝ) ≤ K.D₀ := by
      have := h.w473987 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.w144903.trans h.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.w284973]
  rw [Finset.mem_insert, not_or] at w982678
  refine ⟨w982678.1, fun E hE => ?_⟩
  set E' : w536022 dep → w131897 → ZMod ((P : ℕ) ^ n) :=
    fun α ω => G.w182713 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α
  have w745764 : w239044 ((P : ℕ) ^ n) (G.v099498 dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.v099498 dep z a.frame) (G.w182713 fun l => (z l : ZMod ((P : ℕ) ^ n))) hE
      (G.w855414 _) fun ω => by
        funext ⟨β, b⟩
        cases b <;> simp [G.w182713, G.v099498]
  have hdy :
      dist (A.w420401 P y) (K.level.w515110 P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.w717789 52 :=
    hT P hP w982678.2 E' (by exact_mod_cast w745764)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => w982678.1 (Subtype.ext e.symm)
  have w062544 : w369767 fun ω α => w900112 (a.q : ℕ) a.w734448 z E α ω :=
    w564372 _ z E hq hE.1
  have hunit : K.level.w515110 P (w900112 (a.q : ℕ) a.w734448 z E) (G.wt dep s t) =
      K.level.w515110 P E' (G.wt dep s t) := by
    rw [w322989 hq]
    exact K.level.w934632 P hP E' _ _ w745764.1
  set w := K.level.w530544 P (w900112 (a.q : ℕ) a.w734448 z E) (G.wt dep s t)
  have w752278 : dist w (K.level.w515110 P E' (G.wt dep s t)) ≤
      K.level.w199728 * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.level.w716270 P hP _ _ w062544
  have w595136 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have w128625 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with w132041
  have hzs : K.level.w515110 P E' (G.wt dep s t) =
      (N : ℝ≥0)⁻¹ • K.level.w515110 P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.w026591 P hP).smul E' _ _ w745764.1, inv_smul_smul₀ w128625.ne']
  have w110546 : dist (A.w420401 P y') (K.level.w515110 P E' (G.wt dep s t)) ≤ K.w717789 52 := by
    rw [hzs, w132041, v746865.w817772, w903466.v039638]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.w420401 P y) (K.level.w515110 P E' ((N : ℝ≥0) • G.wt dep s
        t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.w717789 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.w717789 52 := by push_cast; field_simp
  set e := K.w717789 52 + K.level.w199728 * ∑ x, (G.wt (n := n) dep s t x : ℝ) with w768611
  have w469865 : dist (A.w420401 P y') w ≤ e := by
    linarith [dist_triangle (A.w420401 P y') (K.level.w515110 P E' (G.wt dep s t)) w, dist_comm w
      (K.level.w515110 P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm : w.v008408 = ProbabilityTheory.gaussianReal 0 (w225675 w ^ 2).toNNReal :=
    hex.normal _ _ w062544
  set v : ℝ≥0 := (w225675 w ^ 2).toNNReal with w826706
  obtain ⟨hκ₁, hκ₂, -⟩ := h.w001460
  have w573381 : K.w014017 ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have w156420 : w225675 w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) *
        v376252 (w536022 dep) n K.level.κ' x y * G.wt dep s t y := by
      rw [← w903466.w206583]
      exact hz.gram _ _ _ w062544
    rw [w826706, Real.coe_toNNReal _ (sq_nonneg _), w156420]
    linarith [w853889 hs (K.level.w963999.trans hκ₂) hw]
  have w961853 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) w573381
  have w598398 : 0 < v := by exact_mod_cast w961853
  have hsq : K.w014017 / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul w961853.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have w227713 : K.w014017 / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rwa [mul_comm (2 * Real.pi), Real.sqrt_mul w961853.le]
  have w424931 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [w132041, w560912.w927538 (inv_ne_zero w128625.ne')]
    congr 1
    push_cast
    field_simp
  have hr := h.w978070 35
  have hR := w751008 A P y' w v e (K.w717789 35) ((l : ℝ) / N) w598398 hr hnorm w469865
  rw [w424931] at hR
  have hshift : w919496.v560712 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * δ / K.w014017 := by
    refine (w125689 w _ _).trans ?_
    rw [w788802 _ w v w598398 hnorm, w788802 _ w v w598398 hnorm]
    refine (w690640 _ _ _ (Real.sqrt_pos.2 w961853)).trans ?_
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) w605702]
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ, mul_le_mul_of_nonneg_right hl w605702.le]
  have he : e ≤ 2 * K.w717789 52 := by
    have w749115 := (w255425 h hs 1 s t hw.1).2
    have w264636 : 100 * K.w717789 60 ≤ K.w717789 52 := h.w057182 (by norm_num)
    have hX : K.level.w199728 * (K.Q : ℝ) ≤ K.w717789 60 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith [h.w521076]) h.w598881.1) h.w598881.2
    have := mul_le_mul_of_nonneg_left w749115 h.w598881.1
    rw [w768611]
    linarith [(h.w978070 60).le]
  have w502249 : e / K.w717789 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (h.w108856 17)]
    have := h.w257874 (a := 17) (i := 35) (j := 52) rfl
    linarith [mul_le_mul_of_nonneg_right he (h.w108856 17).le]
  have w886000 : 2 * (e / K.w717789 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.w717789 35 := div_nonneg (dist_nonneg.trans w469865) hr.le
    have h1 := pow_le_pow_left₀ he0 w502249 2
    rw [show (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 by rw [div_pow, ← pow_mul]; norm_num]
      at h1
    rw [show 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) by ring]
    linarith
  have w062432 : 2 * K.w717789 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) w227713) (h.w108856 35)]
    have := h.w257874 (a := 35) (i := 0) (j := 35) rfl
    rw [w444176.w346492] at this
    linarith
  have w740289 := w211400 (K.Q : ℝ) h.w768790
  calc w919496.v560712 (A.red P (y.step l)) (w.step b)
      ≤ w919496.v560712 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) +
          w919496.v560712 (w.step ((l : ℝ) / N)) (w.step b) := w919496.w654087 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.w014017 := by linarith

end v235887

end w403962.w816080

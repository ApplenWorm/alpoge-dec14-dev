module
public import P.M51399
public import P.M28423
public import P.M60119
public import P.M70620
public import P.M34458
public import P.M94344
public import P.M03230
public import P.M59409
public import P.M93060
public import P.M56492
public import P.M32419

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w339506 {T β a hi w930615 e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ w930615) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (w930615 + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (w930615 + T ^ (-8 : ℤ)) := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with w836095
  have w966046 : 0 < X := zpow_pos w404670 _
  have w120189 : T ^ (-8 : ℤ) = T * X := by
    rw [w836095, ← zpow_one_add₀ w404670.ne']; norm_num
  have w029736 : T ^ 9 * X = 1 := by
    rw [w836095, ← zpow_natCast, ← zpow_add₀ w404670.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have w941848 : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt w404670.le
    nlinarith
  rw [w120189]
  have h1 : hi * a * w930615 ≤ a * (β * T ^ 2) * w930615 := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left w941848 hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have w714916 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have w456038 : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have w475049 : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [w475049, w029736, mul_one] at w456038
    have w303567 : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

namespace w196957

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p)

def w624312 (w930615 : ℝ) : ℝ := D.cur.k * D.w696289.w056814 * (g.β * sc.T ^ 2) * (w930615 + sc.T ^ (-8 : ℤ))

theorem w417618 (w₀ : C) (V₀ : w131897 → 𝓞 L) (w846249 : Loc V₀)
    (hpr : v780494 (fun o => V₀ o ≠ D.w696289.V none o + D.ul w₀ * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x) (w930615 : ℝ) (hθ₀ : 0 ≤ w930615)
    (hθ : w530770 (w.w420401 p x) (D.w664428 D.w696289.X) ≤ w930615) (q : ℕ) (hq : 2 * w346046 sc g ≤ q) :
    (w.res p).v166931 D.cur.D.v565840 OnePoint.infty q ≤ D.w624312 w930615 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w814361 : 0 < g.β := g.w751549
  have w106705 : g.β ≤ D.w696289.w056814 := D.w696289.w163821
  have w847779 : 0 < D.w696289.w056814 := lt_of_lt_of_le w814361 w106705
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) D.w654594.1.2.2.2.1
  have w076323 : 1 ≤ D.hi := le_trans w195375 (le_trans D.w406919 D.lo_le)
  have w094699 : 0 ≤ D.hi := by linarith
  obtain ⟨w815779, -, -⟩ := w250976.1 D.w696289.w405995
  have w404090 : Loc D.w696289.X := w815779.1
  have hoff : ∀ v, D.w696289.τ • (0 : 𝓞 L) ≠ ((D.cur.cN v : ℤ) : 𝓞 L) := by
    intro v h
    rw [_root_.smul_zero] at h
    have h1 : D.cur.cN v = 0 := by exact_mod_cast h.symm
    have := (D.cur.w802241 v).2
    omega
  have w115161 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    simp [NumberField.house]; positivity
  have hcard : (Fintype.card (w778835 w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [w.w024311, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [← Real.exp_log (pow_pos hN _), Real.log_pow]
    exact Real.exp_le_exp.2 (by linarith [D.w696289.w868008.2])
  have w604393 : v780494 (fun o => (fun v => w136914 (w.v072991 1) v) (D.w696289.X o) ≠
      D.w696289.V none o + (0 : 𝓞 L) * D.w696289.V (some (.inr D.w696289.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    have : (fun o => (fun v => w136914 (w.v072991 1) v) (D.w696289.X o) ≠
        D.w696289.V none o + (0 : 𝓞 L) * D.w696289.V (some (.inr D.w696289.j)) o) = fun _ => False := by
      funext o; simp [w646399.V]
    rw [this, w357961.w080701.v724198.w206529 (fun _ h => h)]
    positivity
  obtain ⟨y, hy, w590547, hyc⟩ := D.cur.w685399 0 hoff w115161 D.hi w076323 D.w518708 (w778835 w.D N) hcard D.w696289.X w815779
    (fun v => w136914 (w.v072991 1) v) w604393 ∅ (by simp) (by simp)
  have w328243 : D.w696289.D₁ ≤ D.w696289.w915440 D.hi ∅ := by
    have hm : 0 ≤ D.hi * ∑ τ', w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), τ')) := by
      refine mul_nonneg w094699 (Finset.sum_nonneg fun τ' _ => Finset.sum_nonneg fun m _ => ?_)
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
        div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
    have heq : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
        ((D.w696289.b (none, D.w696289.τ) m μ : ℝ) - D.w696289.b (some (.inr D.w696289.j), D.w696289.τ) m μ) * min D.hi μ / μ) =
        D.w696289.D₁ := by
      unfold w646399.D₁ w217650
      refine Finset.sum_congr rfl fun m _ => ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      by_cases hd : (D.w696289.a (none, D.w696289.τ) m μ : ℝ) - D.w696289.a (some (.inr D.w696289.j), D.w696289.τ) m μ = 0
      · have : (D.w696289.b (none, D.w696289.τ) m μ : ℝ) - D.w696289.b (some (.inr D.w696289.j), D.w696289.τ) m μ = 0 := by
          simp only [w646399.b, NNReal.coe_mul]; rw [← mul_sub, hd, mul_zero]
        simp [this]
      · have hw := (D.w247121 m μ hd).2
        rw [min_eq_right hw, mul_div_assoc, div_self hμ0.ne', mul_one]
    unfold w646399.w915440
    rw [heq]
    simp
    linarith
  have hg0 : (w025540 (0 : 𝓞 L)).det = 1 := by simp [w025540, Matrix.det_fin_two]
  have w818199 : (w025540 (0 : 𝓞 L)).map p.1.ι = w004295 (((0 : w637941 p.1.P)) : OnePoint (w637941 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w025540, w004295]
  have hcon := (w.res p).w996718 D.cur.D.v565840 hg0 w818199 hy hq
  rw [_root_.smul_zero] at hyc
  set a : ℝ≥0 := (D.cur.k : ℝ≥0) * D.w696289.w056814.toNNReal with w112074
  have ha0 : a ≠ 0 := by
    rw [w112074]; refine mul_ne_zero ?_ ?_
    · have : (0 : ℝ) < D.cur.k := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this.ne'
    · exact (Real.toNNReal_pos.2 w847779).ne'
  have w350021 : (a : ℝ) = D.cur.k * D.w696289.w056814 := by
    rw [w112074, NNReal.coe_mul, Real.coe_toNNReal _ w847779.le]; simp
  set s : OnePoint (w637941 p.1.P) := D.v749107 w₀ with w333378
  have w423081 : ((w.res p).w637387 D.cur.D.v565840).v892529 s = a • D.v932159.v892529 s := by
    rw [w196957.v932159, (w.res p).w794391, ← w112074, smul_inv_smul₀ ha0, (w.res p).w407224]
  have w752278 := D.w413964 (D.ul w₀) (D.off w₀) ?hh w₀ rfl V₀ w846249 hpr x hx
  case hh =>
    have h1 := D.w671160 w₀
    have h0 : 0 ≤ NumberField.house ((D.ul w₀ : 𝓞 L) : L) := NumberField.house_nonneg _
    have w857782 : (1 : ℝ) ≤ sc.T := by linarith
    have hle : 1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 62 * 2 ≤ sc.T ^ 63 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have w619322 : 1 ≤ sc.T ^ 62 := one_le_pow₀ w857782
      linarith
    calc Real.log (1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L)) ≤ Real.log (sc.T ^ 63) :=
          Real.log_le_log (by linarith) hle
      _ = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * (sc.T - 1) := by linarith [Real.log_le_sub_one_of_pos w404670]
      _ ≤ sc.T ^ 2 := by nlinarith
  set w664428 : (w.A.res p.1.P).M.F := D.w664428 D.w696289.X with w172889
  have w674471 : H D.w696289.X ≤ sc.T := by
    rw [w815779.H, w.w024311, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.w696289.w868008.2]
  have w783819 : w225675 w664428 ≤ √sc.T := by
    have h2 : w225675 w664428 ^ 2 = H D.w696289.X := w761826 w404090
    rw [← Real.sqrt_sq (w903466.w603083 w664428)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact w674471)
  have w418967 : D.hi.toNNReal • w664428 = (w.res p).w420401 (D.hi.toNNReal • w851296 w.W D.w696289.X) := by
    rw [(w.res p).w817772]
    have := w405871 w.tov166225 p w404090
    simp only [v166225.w420401] at this
    rw [this]
  have hdy : dist ((w.res p).w420401 y) (D.hi.toNNReal • w664428) ≤ 3 := by
    rw [w418967]; exact le_trans ((w.res p).w429674 _ _) w590547
  set w798017 := D.v932159.v892529 s with w484438
  have w359709 : w530770 w798017 w664428 ≤ w930615 + √sc.T * D.w165681 := by
    have e1 := w903466.w000746 w664428 w798017 (w.w420401 p x)
    have e2 : w225675 w664428 * dist w798017 (w.w420401 p x) ≤ √sc.T * D.w165681 :=
      mul_le_mul w783819 w752278 dist_nonneg (Real.sqrt_nonneg _)
    rw [w903466.w044525 w798017 w664428]
    rw [w903466.w044525] at hθ
    linarith
  set hh := (w.res p).w637387 D.cur.D.v565840 with w502788
  have hw : w530770 (hh.v892529 s) ((w.res p).w420401 y) ≤
      D.hi * (a * (w930615 + √sc.T * D.w165681)) + 3 * w225675 hh := by
    have e1 := w903466.w000746 (hh.v892529 s) ((w.res p).w420401 y) (D.hi.toNNReal • w664428)
    have e2 : w225675 (hh.v892529 s) * dist ((w.res p).w420401 y) (D.hi.toNNReal • w664428) ≤ w225675 hh * 3 := by
      rw [w904492.w628217.w528274]; exact mul_le_mul_of_nonneg_left hdy (w903466.w603083 _)
    have w694113 : w530770 (hh.v892529 s) (D.hi.toNNReal • w664428) = D.hi * (a * w530770 w798017 w664428) := by
      rw [w903466.w659468, w423081, w903466.w126598, Real.coe_toNNReal _ w094699]
    have w033666 : D.hi * (a * w530770 w798017 w664428) ≤ D.hi * (a * (w930615 + √sc.T * D.w165681)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w359709 a.2) w094699
    linarith
  have h0 : D.cur.D.v565840.v201174 - 3 * D.cur.err ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) ((1 : ℝ≥0) • (w.res p).w420401 y) hh +
        (w.res p).v166931 D.cur.D.v565840 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) q := by
    rw [one_smul]
    have w375690 := D.cur.w350803
    have w532320 : (0 : ℝ) ≤ D.cur.k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left w328243 w532320
    linarith
  have w713276 : ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have w375690 : hh.v201174 + ((w.res p).v166931 D.cur.D.v565840 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) q +
      (w.res p).v166931 D.cur.D.v565840 OnePoint.infty q) ≤ D.cur.D.v565840.v201174 + 3 * D.cur.err := by
    have hb := (w.res p).w550941 D.cur.D.v565840 {((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair w713276] at hb
    linarith [D.cur.w354834]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have w137697 := w883580.Field.w993584.w047402 (K := w637941 p.1.P) (p.1.P : ℕ) s 1 (hb := hh) ((w.res p).w340267 _).1
    h0 hw w375690 le_rfl
  have hH : 3 * w225675 hh ≤ D.cur.err := by
    rw [w502788, (w.res p).w596685 D.cur.D.v565840 (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.w658930
  have hfin := w339506 hT w814361 (a := D.cur.k * D.w696289.w056814) (mul_le_mul hk w106705 w814361.le (Nat.cast_nonneg _))
    D.w518708 hθ₀ D.cur.w354834 D.cur.w595755 hH
  rw [w350021] at w137697
  simp only [w196957.w165681, NNReal.coe_one, one_mul] at w137697
  unfold w196957.w624312
  linarith [w137697, hfin]

theorem w698828 {w624312 : ℝ}
    (hOr : ∀ q, 2 * w346046 sc g ≤ q → (w.res p).v166931 D.cur.D.v565840 OnePoint.infty q ≤ w624312)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.w340011 - D.o - w624312 / (D.cur.k * D.w696289.w056814) ≤ w628217.v748064 OnePoint.infty (t • D.w664428 D.Y) D.v932159 :=
  w883580.Field.v690086.w993584.w224961.w714834 D hOr t ht

theorem w806323 {w624312 : ℝ}
    (hOr : ∀ q, 2 * w346046 sc g ≤ q → (w.res p).v166931 D.cur.D.v565840 OnePoint.infty q ≤ w624312) (x : w.W.M.F)
    (hx : w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ))
      D.w696289.V x) :
    dist (D.v932159.v892529 OnePoint.infty) (w.w420401 p x) ≤ D.w165681 + √(2 * w624312 / D.cur.k) / D.w696289.w056814 :=
  w883580.Field.v690086.w993584.w192334.w713504 D hOr x hx

theorem w156230 {w624312 : ℝ}
    (hOr : ∀ q, 2 * w346046 sc g ≤ q → (w.res p).v166931 D.cur.D.v565840 OnePoint.infty q ≤ w624312) (x : w.W.M.F)
    (hx : w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ))
      D.w696289.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.w696289.w056814) :
    t * w225675 (w.w420401 p x) ^ 2 - t * (w225675 (w.w420401 p x) + 1) * sc.T ^ (-8 : ℤ) - t * w624312 / (D.cur.k * D.w696289.w056814 ^ 2) ≤
      w628217.v748064 OnePoint.infty (t • w.w420401 p x) D.v932159 :=
  w883580.Field.v690086.w993584.w317626.w800323 D hOr x hx t ht

end w196957

end w883580.Field.v690086.w993584

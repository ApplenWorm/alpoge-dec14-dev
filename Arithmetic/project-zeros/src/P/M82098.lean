module
public import P.M97185
public import P.M26011
public import P.M40657
public import P.M94344
public import P.M81351
public import P.M03230
public import P.M59409
public import P.M93060
public import P.M56492
public import P.M32419
public import P.M41869
public import P.M06770
public import P.M34234
public import P.M57472

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w196957

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S)


def w624312 (w930615 : ℝ) : ℝ := D.cur.k * D.w696289.w056814 * (D.hi * w930615 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ))

theorem w417618 (w₀ : C) (V₀ : w131897 → 𝓞 L) (w846249 : Loc V₀)
    (hpr : v780494 (fun o => V₀ o ≠ D.w696289.V none o + D.ul w₀ * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x) (w930615 : ℝ) (hθ₀ : 0 ≤ w930615)
    (hθ : w530770 (S.v040221 x) (D.w664428 D.w696289.X) ≤ D.w117776 + w930615) (q : ℕ) (hq : 2 * w346046 sc g ≤ q) :
    S.res.v166931 D.cur.D.v565840 OnePoint.infty q ≤ D.w624312 w930615 := by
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
  have w152636 : D.w696289.w915440 D.hi ∅ = D.hi * D.w696289.w056814 * D.w117776 + D.w696289.D₁ := by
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
    have w749115 : ∑ τ', w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), τ')) = D.w696289.w056814 * D.w117776 := by
      unfold w196957.w117776
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ' _ => w177750.w029934 sc.n w847779.le _
    unfold w646399.w915440
    rw [heq, w749115, Finset.sum_empty, mul_zero, add_zero]
    ring
  have hg0 : (w025540 (0 : 𝓞 L)).det = 1 := by simp [w025540, Matrix.det_fin_two]
  have w818199 : (w025540 (0 : 𝓞 L)).map p.1.ι = w004295 (((0 : w637941 p.1.P)) : OnePoint (w637941 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w025540, w004295]
  have hcon := S.res.w996718 D.cur.D.v565840 hg0 w818199 hy hq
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
  have w423081 : (S.res.w637387 D.cur.D.v565840).v892529 s = a • D.v932159.v892529 s := by
    rw [w196957.v932159, S.res.w794391, ← w112074, smul_inv_smul₀ ha0, S.res.w407224]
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
  set w664428 : S.R.F := D.w664428 D.w696289.X with w172889
  have w674471 : H D.w696289.X ≤ sc.T := by
    rw [w815779.H, w.w024311, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.w696289.w868008.2]
  have w783819 : w225675 w664428 ≤ √sc.T := by
    have h2 : w225675 w664428 ^ 2 = H D.w696289.X := by
      rw [← w903466.w206583]; exact S.w690573 w815779 fun _ _ h => h
    rw [← Real.sqrt_sq (w903466.w603083 w664428)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact w674471)
  have w418967 : D.hi.toNNReal • w664428 = S.v040221 (D.hi.toNNReal • w851296 w.W D.w696289.X) :=
    (S.res.w817772 _ _).symm
  have hdy : dist (S.v040221 y) (D.hi.toNNReal • w664428) ≤ 3 := by
    rw [w418967]; exact le_trans (S.res.w429674 _ _) w590547
  set w798017 := D.v932159.v892529 s with w484438
  have w359709 : w530770 w798017 w664428 ≤ D.w117776 + w930615 + √sc.T * D.w165681 := by
    have e1 := w903466.w000746 w664428 w798017 (S.v040221 x)
    have e2 : w225675 w664428 * dist w798017 (S.v040221 x) ≤ √sc.T * D.w165681 :=
      mul_le_mul w783819 w752278 dist_nonneg (Real.sqrt_nonneg _)
    rw [w903466.w044525 w798017 w664428]
    rw [w903466.w044525] at hθ
    linarith
  set hh := S.res.w637387 D.cur.D.v565840 with w502788
  have hw : w530770 (hh.v892529 s) (S.v040221 y) ≤
      D.hi * (a * D.w117776) + (D.hi * (a * (w930615 + √sc.T * D.w165681)) + 3 * w225675 hh) := by
    have e1 := w903466.w000746 (hh.v892529 s) (S.v040221 y) (D.hi.toNNReal • w664428)
    have e2 : w225675 (hh.v892529 s) * dist (S.v040221 y) (D.hi.toNNReal • w664428) ≤ w225675 hh * 3 := by
      rw [w904492.w628217.w528274]; exact mul_le_mul_of_nonneg_left hdy (w903466.w603083 _)
    have w694113 : w530770 (hh.v892529 s) (D.hi.toNNReal • w664428) = D.hi * (a * w530770 w798017 w664428) := by
      rw [w903466.w659468, w423081, w903466.w126598, Real.coe_toNNReal _ w094699]
    have w033666 : D.hi * (a * w530770 w798017 w664428) ≤ D.hi * (a * (D.w117776 + w930615 + √sc.T * D.w165681)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w359709 a.2) w094699
    linarith
  have h0 : D.cur.D.v565840.v201174 + ((1 : ℝ≥0) : ℝ) * (D.hi * (a * D.w117776)) - 3 * D.cur.err ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) ((1 : ℝ≥0) • S.v040221 y) hh +
        S.res.v166931 D.cur.D.v565840 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) q := by
    rw [one_smul, NNReal.coe_one, one_mul]
    have w375690 := D.cur.w350803
    have hG : (D.cur.k : ℝ) * D.w696289.w915440 D.hi ∅ = D.hi * (a * D.w117776) + D.cur.k * D.w696289.D₁ := by
      rw [w152636, w350021]; ring
    linarith
  have w713276 : ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have w375690 : hh.v201174 + (S.res.v166931 D.cur.D.v565840 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) q +
      S.res.v166931 D.cur.D.v565840 OnePoint.infty q) ≤ D.cur.D.v565840.v201174 + 3 * D.cur.err := by
    have hb := S.res.w550941 D.cur.D.v565840 {((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair w713276] at hb
    linarith [D.cur.w354834]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have w137697 := w920300.v705012.w222834 (K := w637941 p.1.P) (p.1.P : ℕ) s 1 (hb := hh) (S.res.w340267 _).1
    h0 hw w375690 le_rfl
  have hH : 3 * w225675 hh ≤ D.cur.err := by
    rw [w502788, S.res.w596685 D.cur.D.v565840 (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.w658930
  have hfin := w045997.w339506 hT w814361 (a := D.cur.k * D.w696289.w056814)
    (mul_le_mul hk w106705 w814361.le (Nat.cast_nonneg _)) D.w518708 (le_refl (0 : ℝ)) D.cur.w354834 D.cur.w595755 hH
  rw [w350021] at w137697
  simp only [w196957.w165681, NNReal.coe_one, one_mul] at w137697
  unfold w196957.w624312
  linarith [w137697, hfin]

theorem w698828 {Or : ℝ}
    (hOr : ∀ q, 2 * w346046 sc g ≤ q → S.res.v166931 D.cur.D.v565840 OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.w340011 - D.o - Or / (D.cur.k * D.w696289.w056814) ≤ w628217.v748064 OnePoint.infty (t • D.w664428 D.Y) D.v932159 :=
  w224961.w714834 D hOr t ht

theorem w806323 {Or : ℝ}
    (hOr : ∀ q, 2 * w346046 sc g ≤ q → S.res.v166931 D.cur.D.v565840 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ))
      D.w696289.V x) :
    dist (D.v932159.v892529 OnePoint.infty) (S.v040221 x) ≤ D.w165681 + √(2 * Or / D.cur.k) / D.w696289.w056814 :=
  w192334.w713504 D hOr x hx

theorem w156230 {Or : ℝ}
    (hOr : ∀ q, 2 * w346046 sc g ≤ q → S.res.v166931 D.cur.D.v565840 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ))
      D.w696289.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.w696289.w056814) :
    t * w225675 (S.v040221 x) ^ 2 - t * (w225675 (S.v040221 x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.w696289.w056814 ^ 2) ≤
      w628217.v748064 OnePoint.infty (t • S.v040221 x) D.v932159 :=
  w317626.w800323 D hOr x hx t ht


end w196957

end w920300.v705012

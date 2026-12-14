module
public import P.M37104
public import P.M81199
public import P.M59763
public import P.M91942
public import P.M08839
public import P.M26888
public import P.M34458
public import P.M29030
public import P.M92744
public import P.M50357
public import P.M35870
public import P.M31629

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w529625

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (S : w529625 w sc g c σ₀ w743383 w700772 N w340002 C p)

def w079477 : w628217 (w035765 p.1.P) (w.A.res p.1.P).M :=
  (w628217.v254319 (Λ := w035765 p.1.P) (M := (w.A.res p.1.P).M))^[w852458 p - 1] S.D.v932159

namespace w249585

include S in
theorem w487912 : 100 ≤ sc.T := by
  rw [S.T_eq]
  exact S.w509209.trans (le_self_pow₀ (by linarith [S.w509209]) (by norm_num))

include S in
theorem w491435 : 1 ≤ g.β := by
  obtain ⟨-, hW⟩ := S.D.w654594
  obtain ⟨⟨-, -, h3, -⟩, -⟩ := hW
  exact (one_le_pow₀ (by linarith [w487912 S])).trans h3

include S in
theorem w350526 : w998438 p ≤ sc.T := by
  obtain ⟨h1, h2⟩ := w093324.w573806 p
  rw [S.D.card_eq] at h2
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.D.c₀⟩
  have hP : 0 ≤ Real.log (w147085 p : ℝ) := Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)
  have : Real.log (w998438 p) ≤ Real.log (Fintype.card C) := by linarith
  exact ((Real.log_le_log_iff (by linarith) hC).mp this).trans S.D.card_le

theorem w932965 (s : OnePoint (w637941 p.1.P)) (z : (w.A.res p.1.P).M.F) (r : ℝ≥0) :
    w628217.v748064 s (r • z) S.w079477 =
      w998438 p * w628217.v748064 ((w035765 p.1.P).up (w852458 p - 1) s) ((r / w010739 p) • z) S.D.v932159 :=
  w155113.w821795 _ _ _ _ _

theorem w830120 (hτ : S.D.w696289.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.w696289.τ • a) ^ ((p.1.P : ℕ) ^ (w852458 p - 1)) = p.1.ι a) (v : C) :
    (w035765 p.1.P).up (w852458 p - 1) (S.E.v749107 v) = S.D.v749107 v := by
  unfold w196957.v749107
  rw [w155113.w830120, hQ, hτ, one_smul, S.w691220]

theorem w149532 : S.D.v749107 S.D.c₀ = ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) := by
  unfold w196957.v749107
  rw [S.D.w486850, _root_.smul_zero, map_zero]

end w249585

theorem w848873 (hτ : S.D.w696289.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.w696289.τ • a) ^ ((p.1.P : ℕ) ^ (w852458 p - 1)) = p.1.ι a) (w174256 : ℝ≥0)
    (w820497 : (w174256 : ℝ) ≤ S.D.lo) (w642599 : (w174256 : ℝ) ≤ g.β * S.w465045 ^ 2) (hhi : 1 ≤ S.D.hi) :
    S.w472106 S.w079477 w174256 (w998438 p * S.D.hi).toNNReal S.D.w125775 S.D.w117776 := by
  have hT := w249585.w487912 S
  have hβ := w249585.w491435 S
  have w146387 := w249585.w131027 p
  have w869645 := w249585.w350526 S
  have w307765 : 0 < w998438 p := by linarith
  have w759951 : w998438 p ≠ 0 := w307765.ne'
  have w132871 := S.w509209
  have w414016 := S.T_eq
  have w070215 : w998438 p * S.D.o ≤ S.w195518 := w874189.w054150 w132871 w414016 g.w751549 w307765.le w869645
  have hx0 := w603083 (w.w420401 p (S.xs S.D.c₀))
  have hxs : w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 ≤ S.w465045 ^ 6 := S.w024251
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    w874189.w408000 hT (NumberField.house_nonneg _) (S.D.w671160 v)
  have w094699 : 0 < S.D.hi := lt_of_lt_of_le g.w751549 (S.D.w406919.trans S.D.lo_le)
  have w775400 : 0 ≤ w998438 p * S.D.hi := mul_nonneg w307765.le w094699.le
  have w309376 : (((w998438 p * S.D.hi).toNNReal : ℝ≥0) : ℝ) = w998438 p * S.D.hi := Real.coe_toNNReal _ w775400
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.w751549.le) (zpow_nonneg (by linarith) _)
  refine ⟨w155113.w361703 _ S.D.w361703, ?_, ?_, ?_, ?_, ?_⟩
  · have w240417 : w225675 S.w079477 = w225675 S.D.v932159 := w155113.w362796 _ _
    obtain ⟨V₀, w846249, hpr, hx⟩ := S.w265822 S.D.c₀
    have h1 := S.D.w075954 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (hh _) V₀ w846249 hpr _ hx
    have h2 := w874189.w175275 w132871 w414016 hx0 hxs
    rw [w240417]
    show w225675 S.D.v932159 ^ 2 ≤ w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 + S.w465045 ^ (-200 : ℤ)
    linarith
  · have w121947 : S.w079477.v201174 = w998438 p * S.D.v932159.v201174 := w155113.w620601 _ S.D.w361703
    have w727232 : S.E.w664428 S.E.Y = S.D.w664428 S.D.Y := congrArg (w851296 (w.A.res p.1.P)) S.w800080
    rw [w727232, w249585.w932965, w121947, w155113.v769256, w309376]
    set r : ℝ≥0 := (w998438 p * S.D.hi).toNNReal / w249585.w010739 p with hr'
    have hr : (r : ℝ) = S.D.hi := by
      rw [hr', NNReal.coe_div, w249585.w409116, w309376]
      field_simp
    have h := S.D.w946472 r (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hr]; exact hhi) (by rw [hr])
      (by rw [hr]; exact S.D.w518708)
    rw [hr] at h
    have h' := mul_le_mul_of_nonneg_left h w307765.le
    linarith
  · intro v
    have w221785 : S.E.w248530 v = S.D.w248530 v := by simp only [w196957.w248530, S.X_eq, S.w691220, S.w800080]
    have hF : S.E.w664428 (fun o => (S.E.w248530 v o, S.E.w696289.T₀ o)) = S.D.w664428 (fun o => (S.D.w248530 v o, S.D.w696289.T₀ o)) := by
      rw [w221785, S.w826658]
    rw [hF, w249585.w932965, w249585.w830120 S hτ hQ]
    set r : ℝ≥0 := w174256 / w249585.w010739 p with hr'
    have hr : (r : ℝ) = w174256 / w998438 p := by rw [hr', NNReal.coe_div, w249585.w409116]
    have h := S.D.w255323 v r (by rw [hr]; exact (div_le_self (NNReal.coe_nonneg w174256) w146387).trans w820497)
    have h' := mul_le_mul_of_nonneg_left h w307765.le
    have e : w998438 p * ((r : ℝ) * S.D.w125775) = w174256 * S.D.w125775 := by rw [hr]; field_simp
    linarith
  · intro v
    obtain ⟨V, hV, hp, hxv⟩ := S.w265822 v
    rw [w249585.w932965, w249585.w830120 S hτ hQ]
    have hδ : (S.δ : ℝ) = S.w465045 ^ (-40 : ℤ) := Real.coe_toNNReal _ (zpow_nonneg (by linarith) _)
    set r : ℝ≥0 := S.δ * w174256 / w249585.w010739 p with hr'
    have hr : (r : ℝ) = S.w465045 ^ (-40 : ℤ) * w174256 / w998438 p := by
      rw [hr', NNReal.coe_div, w249585.w409116, NNReal.coe_mul, hδ]
    have w560937 : S.w465045 ^ (-40 : ℤ) * w174256 ≤ g.β := by
      have e : S.w465045 ^ (-40 : ℤ) * S.w465045 ^ 2 = S.w465045 ^ (-38 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt (by linarith))]
        norm_num
      have w959454 : S.w465045 ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
      calc S.w465045 ^ (-40 : ℤ) * w174256 ≤ S.w465045 ^ (-40 : ℤ) * (g.β * S.w465045 ^ 2) :=
            mul_le_mul_of_nonneg_left w642599 (zpow_nonneg (by linarith) _)
        _ = g.β * (S.w465045 ^ (-40 : ℤ) * S.w465045 ^ 2) := by ring
        _ ≤ g.β * 1 := by rw [e]; exact mul_le_mul_of_nonneg_left w959454 g.w751549.le
        _ = g.β := mul_one _
    have w989410 : (r : ℝ) ≤ S.D.w696289.w056814 := by
      rw [hr, S.w309587]
      exact (div_le_self (mul_nonneg (zpow_nonneg (by linarith) _) (NNReal.coe_nonneg w174256)) w146387).trans w560937
    have h := S.D.w573146 (S.D.ul v) (S.D.off v) (hh v) v rfl V hV hp (S.xs v) hxv r w989410
    rw [S.w632920 v] at h
    have w032394 := w874189.w037329 w132871 w414016 g.w751549 (NNReal.coe_nonneg w174256) w642599 hx0 hxs
    have h' := mul_le_mul_of_nonneg_left h w307765.le
    have key : w998438 p * ((r : ℝ) * w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 -
        r * (w225675 (w.w420401 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        S.w465045 ^ (-40 : ℤ) * w174256 * w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 -
        S.w465045 ^ (-40 : ℤ) * w174256 * ((w225675 (w.w420401 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) := by
      rw [hr]
      field_simp
    show ((S.δ * w174256 : ℝ≥0) : ℝ) * w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 - g.β * S.w465045 ^ (-140 : ℤ) ≤
      w998438 p * w628217.v748064 (S.D.v749107 v) (r • w.w420401 p (S.xs v)) S.D.v932159
    rw [NNReal.coe_mul, hδ]
    linarith
  · have w790517 : w530770 S.w079477 (w628217.w220534 (w035765 p.1.P) (w.w420401 p (S.B.v480196 w.W))) =
        w530770 S.D.v932159 (w628217.w220534 (w035765 p.1.P) (w.w420401 p (S.B.v480196 w.W))) := w155113.w466530 _ _ _
    rw [w790517, w309376]
    have h := S.D.w578267 S.B S.hB
    have h' := mul_le_mul_of_nonneg_left h w775400
    have w813904 : 0 < g.β * sc.T ^ 2 := mul_pos g.w751549 (pow_pos (by linarith) 2)
    have w513270 : S.D.hi / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ S.D.w518708 w813904.le
    have key : w998438 p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) ≤ w998438 p * S.D.o := by
      calc w998438 p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) = w998438 p * S.D.o * (S.D.hi / (g.β * sc.T ^ 2)) := by ring
        _ ≤ w998438 p * S.D.o * 1 := mul_le_mul_of_nonneg_left w513270 (mul_nonneg w307765.le ho)
        _ = w998438 p * S.D.o := mul_one _
    linarith

theorem w476781 (hτ : S.D.w696289.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.w696289.τ • a) ^ ((p.1.P : ℕ) ^ (w852458 p - 1)) = p.1.ι a)
    (hη : S.w465045⁻¹ ≤ g.η) (w387727 : g.η ≤ 1) (hθ : S.E.hi ≤ Real.exp (-g.η) * S.D.lo * w998438 p)
    (w663229 : 1 ≤ Real.exp (-g.η) * S.D.lo * w998438 p) (w437934 : Real.exp (-g.η) * S.D.lo * w998438 p ≤ g.β * S.w465045 ^ 3) :
    w530770 S.w079477 S.E.v932159 ≤ w530770 (w.w420401 p S.u') (S.Φ S.D.c₀) + S.w465045 ^ (-31 : ℤ) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT := w249585.w487912 S
  have hβ := w249585.w491435 S
  have w146387 := w249585.w131027 p
  have w307765 : 0 < w998438 p := by linarith
  have w759951 : w998438 p ≠ 0 := w307765.ne'
  have w132871 := S.w509209
  have w414016 := S.T_eq
  have hlo : g.β ≤ S.D.lo := S.D.w406919
  have w458178 := g.w890138
  obtain ⟨w004707, w262054⟩ : ∃ t : ℝ, t = Real.exp (-g.η) := ⟨_, rfl⟩
  rw [← w262054] at hθ w663229 w437934
  have w266284 : 0 < w004707 := w262054 ▸ Real.exp_pos _
  have w592488 : w004707 ≠ 0 := w266284.ne'
  have w159688 : w004707 < 1 := by
    have := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero, ← w262054] at this
  have w158667 : 1 / 3 ≤ w004707 := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp (-1) ≤ w004707 := w262054 ▸ Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) h3.le
    linarith
  have w268683 : 0 ≤ S.D.lo * w998438 p := mul_nonneg (g.w751549.le.trans hlo) w307765.le
  have w824960 : S.D.lo * w998438 p ≤ 3 * g.β * S.w465045 ^ 3 := by
    have := mul_le_mul_of_nonneg_right w158667 w268683
    linarith
  have w853793 : w998438 p ≤ 3 * S.w465045 ^ 3 := by
    have : g.β * w998438 p ≤ g.β * (3 * S.w465045 ^ 3) := by
      have := mul_le_mul_of_nonneg_right hlo w307765.le
      linarith
    exact le_of_mul_le_mul_left this g.w751549
  obtain ⟨θ, w103763⟩ : ∃ t : ℝ≥0, (t : ℝ) = w004707 := ⟨⟨w004707, w266284.le⟩, rfl⟩
  obtain ⟨b, hbc⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨g.β, g.w751549.le⟩, rfl⟩
  obtain ⟨w975862, w187204⟩ : ∃ t : ℝ≥0, (t : ℝ) = w004707 * S.D.lo * w998438 p :=
    ⟨⟨w004707 * S.D.lo * w998438 p, by have := mul_nonneg w266284.le w268683; linarith⟩, rfl⟩
  rw [← w187204] at hθ w663229 w437934
  have w965683 : 0 < θ := NNReal.coe_pos.mp (w103763 ▸ w266284)
  have w345045 : θ < 1 := NNReal.coe_lt_coe.mp (by rw [w103763, NNReal.coe_one]; exact w159688)
  obtain ⟨ε, w998105⟩ : ∃ e : ℝ≥0, e = (1 - θ) * b := ⟨_, rfl⟩
  have w168476 : (ε : ℝ) = (1 - w004707) * g.β := by
    rw [w998105, NNReal.coe_mul, NNReal.coe_sub w345045.le, NNReal.coe_one, w103763, hbc]
  have w921392 : g.β / (2 * S.w465045) ≤ (ε : ℝ) := by
    rw [w168476, w262054]
    exact w022318 (by linarith) hη w387727 g.w751549.le
  have w498280 : (0 : ℝ) < ε := lt_of_lt_of_le (div_pos g.w751549 (by linarith)) w921392
  have hε0 : 0 < ε := NNReal.coe_pos.mp w498280
  have w441559 : ε / (1 - θ) = b := by
    rw [w998105]
    exact mul_div_cancel_left₀ b (tsub_pos_of_lt w345045).ne'
  obtain ⟨V₀, w846249, hpr, hx⟩ := S.w265822 S.D.c₀
  have hh := w874189.w408000 hT (NumberField.house_nonneg _) (S.D.w671160 S.D.c₀)
  have w660000 := w249585.w149532 S
  have w795263 := w155113.w972818 (P := p.1.P) (w852458 p - 1)
  have hbx : w.w420401 p (S.w554734.top w.W) = S.D.w664428 S.D.w696289.X := (w459508 w.tov166225 p S.w554734).trans S.hBX.top
  have w783819 : S.E.w664428 S.E.w696289.X = S.D.w664428 S.D.w696289.X := congrArg (w851296 (w.A.res p.1.P)) S.X_eq
  have hx0 := w603083 (w.w420401 p (S.xs S.D.c₀))
  have hxs : w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 ≤ S.w465045 ^ 6 := S.w024251
  have w038272 : (0 : ℝ) ≤ S.w465045 := by linarith
  have w254762 : w225675 (w.w420401 p (S.xs S.D.c₀)) ≤ S.w465045 ^ 3 :=
    w249585.w986281 hx0 (pow_nonneg w038272 3) (hxs.trans_eq (by ring))
  have hF0 := w603083 (S.D.w664428 S.D.w696289.X)
  have w601808 : w225675 (S.D.w664428 S.D.w696289.X) ≤ S.w465045 :=
    w249585.w986281 hF0 w038272 (S.w150620.trans (by nlinarith))
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.w751549.le) (zpow_nonneg (by linarith) _)
  have w795835 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  obtain ⟨w836701, w730512⟩ : ∃ o : ℝ, o = S.D.lo * w998438 p * S.w257478 + w998438 p * S.D.o +
      g.β * (w225675 (w.w420401 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ o : ℝ, o = (w975862 : ℝ) * (S.D.w340011 + S.w257478) := ⟨_, rfl⟩
  have w655147 : 0 ≤ g.β * (w225675 (w.w420401 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) :=
    mul_nonneg (mul_nonneg g.w751549.le (by linarith)) w795835
  have w842549 : 0 ≤ S.D.lo * w998438 p * S.w257478 := mul_nonneg w268683 S.w677612
  have w277335 := mul_nonneg w307765.le ho
  have h1 : m / θ - w836701 ≤ w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (θ⁻¹ • (w975862 • S.D.w664428 S.D.w696289.X)) S.w079477 := by
    rw [_root_.smul_smul, w249585.w932965, w795263]
    have hr : ((θ⁻¹ * w975862 / w249585.w010739 p : ℝ≥0) : ℝ) = S.D.lo := by
      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv, w249585.w409116, w103763, w187204, div_eq_iff w759951,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ w592488, one_mul]
    have hc := S.D.w179061 _ hr.le
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc w307765.le
    have em : m / (θ : ℝ) = S.D.lo * w998438 p * (S.D.w340011 + S.w257478) := by
      rw [hm, w187204, w103763, div_eq_iff w592488]
      ring
    rw [em, w730512]
    linarith
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 - w836701 ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) ((ε / (1 - θ)) • w.w420401 p (S.xs S.D.c₀)) S.w079477 := by
    rw [w441559, w249585.w932965, w795263, ← w660000, hbc]
    have hr : ((b / w249585.w010739 p : ℝ≥0) : ℝ) = g.β / w998438 p := by
      rw [NNReal.coe_div, w249585.w409116, hbc]
    have w989410 : ((b / w249585.w010739 p : ℝ≥0) : ℝ) ≤ S.D.w696289.w056814 := by
      rw [hr, S.w309587]
      exact div_le_self g.w751549.le w146387
    have hc := S.D.w573146 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ w846249 hpr (S.xs S.D.c₀) hx _ w989410
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc w307765.le
    have key : w998438 p * (g.β / w998438 p * w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 - g.β / w998438 p * (w225675 (w.w420401 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        g.β * w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 - g.β * (w225675 (w.w420401 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
      field_simp
    rw [w730512]
    linarith
  have h3 : w530770 (w975862 • S.D.w664428 S.D.w696289.X) (w.w420401 p (S.xs S.D.c₀)) ≤ m := by
    rw [w126598, w044525, hm]
    exact mul_le_mul_of_nonneg_left S.w973076 (NNReal.coe_nonneg w975862)
  have h4 : dist (S.w079477.v892529 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P))) (w.w420401 p (S.xs S.D.c₀)) ≤ S.D.w165681 := by
    have e : S.w079477.v892529 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) = S.D.v932159.v892529 ((w035765 p.1.P).up (w852458 p - 1) ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P))) := w155113.v892529 _ _ _
    rw [e, w795263, ← w660000]
    exact S.D.w413964 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ w846249 hpr _ hx
  have G : (ε : ℝ) * w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 - w836701 - w225675 (w975862 • S.D.w664428 S.D.w696289.X) * S.D.w165681 ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (w975862 • S.D.w664428 S.D.w696289.X ⊞₂ ε • w.w420401 p (S.xs S.D.c₀)) S.w079477 - w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (w975862 • S.D.w664428 S.D.w696289.X) S.w079477 :=
    w464261 (p.1.P : ℕ) ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) θ ε w965683 w345045 hε0 h1 h2 h3 h4
  have w339905 : w560912.w880964 (w975862 • S.D.w664428 S.D.w696289.X) (w975862 • w.w420401 p (S.w554734.v480196 w.W)) := by
    rw [← hbx]
    exact w249585.w586972 S.w658236 w975862
  have hk : w560912.w746031 (w975862 • S.D.w664428 S.D.w696289.X) (w975862 • w.w420401 p (S.w554734.v480196 w.W)) (w.w420401 p (S.xs S.D.c₀)) := by
    rw [← hbx]
    exact w249585.w426290 S.w382700 w975862
  have w169087 : (ε : ℝ) * w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 - (w836701 + w225675 (w975862 • S.D.w664428 S.D.w696289.X) * S.D.w165681) ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (w975862 • S.D.w664428 S.D.w696289.X ⊞₂ ε • w.w420401 p (S.xs S.D.c₀)) S.w079477 - w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (w975862 • S.D.w664428 S.D.w696289.X) S.w079477 := by
    linarith [G]
  have w240417 : w225675 S.w079477 = w225675 S.D.v932159 := w155113.w362796 _ _
  have hζ : w225675 S.w079477 ^ 2 ≤ w225675 (w.w420401 p (S.xs S.D.c₀)) ^ 2 + (w225675 (w.w420401 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
    rw [w240417]
    exact S.D.w075954 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh V₀ w846249 hpr _ hx
  have htT : (w975862 : ℝ) ≤ g.β * sc.T ^ 2 := by
    refine w437934.trans (mul_le_mul_of_nonneg_left ?_ g.w751549.le)
    rw [w414016, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have w152810 : -S.E.o ≤ w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (w975862 • S.D.w664428 S.D.w696289.X) S.E.v932159 - S.E.v932159.v201174 := by
    have := S.E.w532773 w975862 (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact w663229) hθ htT
    rwa [w783819] at this
  have w423081 := S.E.w806323 S.w024472 S.u' S.w919740
  have hβ' : -((w975862 : ℝ) * S.w257478) ≤ w530770 (w.w420401 p S.u') (w975862 • w.w420401 p (S.w554734.v480196 w.W)) := by
    rw [w659468]
    have := mul_le_mul_of_nonneg_left S.w050235 (NNReal.coe_nonneg w975862)
    linarith
  have w922546 : (ε : ℝ) * w530770 S.w079477 S.E.v932159 ≤ (ε : ℝ) * w530770 (w.w420401 p S.u') (w.w420401 p (S.xs S.D.c₀)) + (w975862 : ℝ) * S.w257478 - -S.E.o +
      (S.E.w165681 + √(2 * S.E.w624312 (6 * S.E.w165681 * √sc.T) / S.E.cur.k) / S.E.w696289.w056814) *
        (w225675 (w975862 • S.D.w664428 S.D.w696289.X) + (ε : ℝ) * w225675 (w.w420401 p (S.xs S.D.c₀))) +
      w225675 S.E.v932159 * √((ε : ℝ) ^ 2 *
        ((w225675 (w.w420401 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) + 2 * (ε : ℝ) * (w836701 + w225675 (w975862 • S.D.w664428 S.D.w696289.X) * S.D.w165681)) :=
    swap (p.1.P : ℕ) ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) OnePoint.infty ε w339905 hk w169087 hζ S.E.w361703 w152810 w423081 hβ'
  have w333658 := w603083 (w975862 • S.D.w664428 S.D.w696289.X)
  have hz : w225675 (w975862 • S.D.w664428 S.D.w696289.X) ≤ g.β * S.w465045 ^ 4 := by
    rw [w889675]
    calc (w975862 : ℝ) * w225675 (S.D.w664428 S.D.w696289.X) ≤ (g.β * S.w465045 ^ 3) * S.w465045 :=
          mul_le_mul w437934 w601808 hF0 (mul_nonneg g.w751549.le (pow_nonneg w038272 3))
      _ = g.β * S.w465045 ^ 4 := by ring
  have w038838 := w603083 S.E.v932159
  have w882668 : w225675 S.E.v932159 ≤ 2 * S.w465045 ^ 3 := by
    have h1 := S.E.w008731 S.u' S.w919740
    have h2 := w874189.w175275 w132871 w414016 (w603083 (w.w420401 p S.u')) S.w691713
    have h3 : S.w465045 ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h4 : (1 : ℝ) ≤ S.w465045 ^ 6 := one_le_pow₀ (by linarith)
    refine w249585.w986281 w038838 (by have := pow_nonneg w038272 3; linarith) ?_
    have e : (2 * S.w465045 ^ 3) ^ 2 = 4 * S.w465045 ^ 6 := by ring
    rw [e]
    linarith [S.w691713]
  have w532320 : (0 : ℝ) < S.E.cur.k := by
    rw [S.E.cur.hk]
    exact_mod_cast Nat.ceil_pos.mpr (pow_pos (by linarith) 60)
  have ho₂ : S.E.w165681 + √(2 * S.E.w624312 (6 * S.E.w165681 * √sc.T) / S.E.cur.k) / S.E.w696289.w056814 ≤
      9 * sc.T ^ (-3 : ℤ) :=
    w520048.w382672 hT hβ S.E.w696289.w163821 w532320
  have w979433 : 0 ≤ S.E.w165681 + √(2 * S.E.w624312 (6 * S.E.w165681 * √sc.T) / S.E.cur.k) / S.E.w696289.w056814 :=
    add_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))
      (div_nonneg (Real.sqrt_nonneg _) (g.w751549.le.trans S.E.w696289.w163821))
  have hE := w520048.w575642 (w687485 := S.w465045) (T := sc.T) (β := g.β) (ε := (ε : ℝ)) (t := (w975862 : ℝ))
    (nz := w225675 (w975862 • S.D.w664428 S.D.w696289.X)) (w524383 := w225675 (w.w420401 p (S.xs S.D.c₀))) (w162549 := w225675 S.E.v932159)
    (o₂ := S.E.w165681 + √(2 * S.E.w624312 (6 * S.E.w165681 * √sc.T) / S.E.cur.k) / S.E.w696289.w056814) (w257478 := S.w257478)
    (w587689 := S.D.lo * w998438 p) (Q := w998438 p) (w233144 := S.E.o) (o₁ := (w225675 (w.w420401 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))
    (g := w836701 + w225675 (w975862 • S.D.w664428 S.D.w696289.X) * S.D.w165681) w132871 w414016 hβ w921392 (NNReal.coe_nonneg w975862) w437934 w333658 hz hx0 w254762 w038838 w882668
    w979433 ho₂ S.w677612 S.w884194 w307765.le w853793 w268683 w824960 rfl (mul_nonneg (by linarith) w795835) le_rfl
    (add_nonneg (by rw [w730512]; linarith) (mul_nonneg w333658 (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))))
    (le_of_eq (by subst w730512; rfl))
  have hfin : (ε : ℝ) * w530770 S.w079477 S.E.v932159 ≤ (ε : ℝ) * (w530770 (w.w420401 p S.u') (w.w420401 p (S.xs S.D.c₀)) + S.w465045 ^ (-31 : ℤ)) := by
    rw [mul_add]
    linarith [w922546, hE]
  exact le_of_mul_le_mul_left hfin w498280

end w529625

end w883580.Field.v690086.w993584

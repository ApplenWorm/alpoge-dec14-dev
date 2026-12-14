module

public import P.M49040
public import P.M79310
public import P.M26011
public import P.M58795
public import P.M82098
public import P.M40657
public import P.M91942
public import P.M59763
public import P.M92744
public import P.M88706
public import P.M34667
public import P.M66584

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w504737

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p}

theorem w986281 {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (h : x ^ 2 ≤ a) : x ≤ a := by
  nlinarith

theorem w929463 {n x w048350 T : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (w051239 : 1 ≤ w048350) (hT : 100 ≤ T) (w859824 : x ^ 2 ≤ w048350)
    (h : n ^ 2 ≤ x ^ 2 + (x + 1) * T ^ (-8 : ℤ)) : n ≤ 2 * w048350 := by
  have w795835 : T ^ (-8 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have w201966 : 0 ≤ T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have hx' := w986281 hx w051239 w859824
  have h2 : n ^ 2 ≤ (2 * w048350) ^ 2 := by nlinarith
  nlinarith

end w504737

open w504737 in
theorem w377589 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] (N : ℕ) [NeZero N]
    (w340002 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (w340002 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : v916385 w.toExt)
    (p : v921748 L) (S : w379801 w.tov166225 cp p) (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) →
    w530770 Q.w079477 Q.w186325 ≤ w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') + K * Q.w048350 ^ K * (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w sc g c σ₀ w674330 w399631 w743383 w700772 w514551 w532452 w760360 w852352 N w771264 w340002 w743392 C w314678 w891766 cp p S Q ha
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hθ₀ := Q.w960454
  have w051239 := Q.w589432
  have w966046 : 0 ≤ Q.w930615 + sc.T⁻¹ := by have := inv_nonneg.2 (show (0 : ℝ) ≤ sc.T by linarith); linarith
  suffices w137697 : w530770 Q.w079477 Q.w186325 ≤
      w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') + 100 * Q.w048350 ^ 6 * (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) by
    have w911673 : Q.w048350 ^ 6 ≤ Q.w048350 ^ (100 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le w051239 (by norm_num)
    have hXe : 0 ≤ (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg w966046 _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w911673 (by norm_num : (0 : ℝ) ≤ 100)) hXe
    linarith
  obtain ⟨V₀, w846249, hpr, w592256⟩ := Q.w265822 Q.D.c₀
  have hlh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    w883580.Field.v690086.w993584.w701696.w668889 hT (NumberField.house_nonneg _) (Q.D.w671160 _)
  have w446003 := w196957.w075954 (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh V₀ w846249 hpr _ w592256
  have w425667 := w196957.w008731 (D := Q.E) Q.u' Q.w919740
  have hnx := Q.w847700.1
  have hny := Q.w847700.2.2
  have w074061 : w225675 Q.D.v932159 ≤ 2 * Q.w048350 := w929463 (w603083 _) (w603083 _) w051239 hT hnx w446003
  have w799847 : w225675 Q.E.v932159 ≤ 2 * Q.w048350 := w929463 (w603083 _) (w603083 _) w051239 hT hny w425667
  have w714772 : w225675 Q.w079477 = w225675 Q.D.v932159 := (Q.w793004 (S.v040221 Q.u')).1
  have w690780 : w225675 Q.w186325 = w225675 Q.E.v932159 := (Q.w793004 (S.v040221 Q.u')).2.1
  have w719159 := w986281 (w603083 _) w051239 hnx
  have w166715 := w986281 (w603083 _) w051239 hny
  rcases le_or_gt 1 (Q.w930615 + sc.T⁻¹) with hX1 | hX1
  ·
    have h1 := (abs_le.mp (w248048 Q.w079477 Q.w186325)).2
    have h2 := (abs_le.mp (w248048 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u'))).1
    rw [w714772, w690780] at h1
    have hXe : 1 ≤ (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hX1 (by norm_num)
    have hZ2 : Q.w048350 * Q.w048350 ≤ Q.w048350 ^ 6 := by
      rw [← _root_.sq]
      exact pow_le_pow_right₀ w051239 (by norm_num)
    have hp1 : w225675 Q.D.v932159 * w225675 Q.E.v932159 ≤ 2 * Q.w048350 * (2 * Q.w048350) :=
      mul_le_mul w074061 w799847 (w603083 _) (by linarith)
    have hp2 : w225675 (S.v040221 (Q.xs Q.D.c₀)) * w225675 (S.v040221 Q.u') ≤ Q.w048350 * Q.w048350 :=
      mul_le_mul w719159 w166715 (w603083 _) (by linarith)
    have w019127 : 0 ≤ Q.w048350 ^ 6 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hXe w019127
    nlinarith
  ·
    have w195375 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans Q.D.w654594.1.2.2.2.1
    have w814361 : 0 < g.β := g.w751549
    have w458178 := g.w890138
    have w746178 : g.β ≤ Q.E.w696289.w056814 := Q.E.w696289.w163821
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have w615100 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
    have w101282 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
    have w772296 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := by linarith
    have w293165 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by linarith
    have w742603 : 0 < Real.exp (-g.η) := Real.exp_pos _
    have w239113 : Real.exp (-g.η) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have w971163 : 0 ≤ Q.E.lo := by linarith [Q.E.w406919]
    have w094699 : 0 ≤ Q.E.hi := w971163.trans Q.E.lo_le
    have w191897 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo ≤ g.β * Q.w048350 :=
      (mul_le_mul_of_nonneg_left Q.E.lo_le w293165).trans Q.w825179.2
    have hZT : Q.w048350 ≤ sc.T ^ 2 := by
      refine Q.w858998.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    obtain ⟨θ, w103763⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, w742603.le⟩, rfl⟩
    obtain ⟨w371259, w971392⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, w814361.le⟩, rfl⟩
    obtain ⟨w170394, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = Q.E.lo := ⟨⟨_, w971163⟩, rfl⟩
    have w663229 : θ < 1 := by rw [← NNReal.coe_lt_coe, w103763, NNReal.coe_one]; exact w239113
    have w965683 : 0 < θ := by rw [← NNReal.coe_pos, w103763]; exact w742603
    have w373346 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt w663229
    obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * w170394) := ⟨_, rfl⟩
    have htc : (t : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) := by
      rw [htd, NNReal.coe_mul, NNReal.coe_mul, w103763, hloc]
      norm_cast
    obtain ⟨ε, w998105⟩ : ∃ e : ℝ≥0, e = (1 - θ) * w371259 := ⟨_, rfl⟩
    have w168476 : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
      rw [w998105, NNReal.coe_mul, NNReal.coe_sub w663229.le, NNReal.coe_one, w103763, w971392]
    have hε0 : 0 < ε := by
      rw [w998105]; exact mul_pos w373346 (by rw [← NNReal.coe_pos, w971392]; exact w814361)
    have w343387 : ε / (1 - θ) = w371259 := by rw [w998105, mul_div_cancel_left₀ _ w373346.ne']
    have w959106 : (t : ℝ) ≤ g.β * Q.w048350 := by
      rw [htc]
      exact (mul_le_of_le_one_left (mul_nonneg w293165 w971163) w239113.le).trans w191897
    obtain ⟨V₁, hV₁, w668570, w882212⟩ := Q.w713545 Q.v₁
    rw [← Q.w691220] at w668570
    have hOr : ∀ q, 2 * w346046 sc g ≤ q → S.res.v166931 Q.E.cur.D.v565840 OnePoint.infty q ≤ Q.E.w624312 Q.w930615 :=
      fun q hq => w196957.w417618 (D := Q.E) Q.v₁ V₁ hV₁ w668570 (Q.us Q.v₁) w882212 Q.w930615 hθ₀ Q.w026093 q hq
    have w532320 : (0 : ℝ) ≤ Q.E.cur.k := Nat.cast_nonneg _
    have w847779 : 0 < Q.E.w696289.w056814 := by linarith
    have w772904 : 0 ≤ Q.E.w624312 Q.w930615 := by
      unfold w196957.w624312
      have : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
      positivity
    have w795835 : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
    have w787238 : 0 ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
    obtain ⟨w836701, w730512⟩ : ∃ o : ℝ, o = ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.w930615 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.w624312 Q.w930615 / (Q.E.cur.k * Q.E.w696289.w056814)) + g.β * (w225675 (S.v040221 Q.u') + 1) * sc.T ^ (-8 : ℤ) +
        g.β * Q.E.w624312 Q.w930615 / (Q.E.cur.k * Q.E.w696289.w056814 ^ 2) := ⟨_, rfl⟩
    have w628155 : 0 ≤ Q.E.w624312 Q.w930615 / (Q.E.cur.k * Q.E.w696289.w056814) := by positivity
    have w391020 : 0 ≤ g.β * Q.E.w624312 Q.w930615 / (Q.E.cur.k * Q.E.w696289.w056814 ^ 2) := by positivity
    have w752231 : 0 ≤ g.β * (w225675 (S.v040221 Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      have := w603083 (S.v040221 Q.u'); positivity
    have w527174 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.w930615 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.w624312 Q.w930615 / (Q.E.cur.k * Q.E.w696289.w056814)) := by positivity
    have hY : Q.E.w664428 Q.E.Y = Q.D.w664428 Q.D.Y := by simp only [w196957.w664428, Q.w800080]
    have w897846 : Q.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have w767005 : Q.D.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have w398403 : Q.E.w165681 = 4 * sc.T ^ (-9 : ℤ) := rfl
    have w327396 : Q.D.w165681 = 4 * sc.T ^ (-9 : ℤ) := rfl
    have w546710 : Q.w186325 = (w628217.v254319 (Λ := w035765 p.1.P) (M := S.R))^[Q.b'] Q.E.v932159 := rfl
    have w704338 : Q.w079477 = (w628217.v254319 (Λ := w035765 p.1.P) (M := S.R))^[Q.b] Q.D.v932159 := rfl
    have hg1 : (t : ℝ) * (Q.E.w340011 + Q.w930615) / θ - w836701 ≤
        w628217.v748064 OnePoint.infty (θ⁻¹ • (t • Q.D.w664428 Q.D.Y)) Q.w186325 := by
      have hs : θ⁻¹ • (t • Q.D.w664428 Q.D.Y) = ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * w170394) • Q.D.w664428 Q.D.Y := by
        rw [smul_smul, htd, inv_mul_cancel_left₀ w965683.ne']
      have w713276 : ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) ≠ 0 := by
        have := p.1.P.2.pos
        positivity
      rw [hs, w546710, w883580.Field.v690086.w993584.w155113.w821795, w883580.Field.v690086.w993584.w155113.v769256,
        mul_div_cancel_left₀ _ w713276]
      have w800715 := w196957.w698828 (D := Q.E) hOr w170394 hloc.le
      rw [hY, hloc, w897846] at w800715
      have e1 : (t : ℝ) * (Q.E.w340011 + Q.w930615) / θ =
          ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo * (Q.E.w340011 + Q.w930615) := by
        rw [div_eq_iff (by rw [w103763]; exact w742603.ne'), htc, w103763]
        ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left w800715 w293165
      linarith [w730512, w391020, w752231]
    have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * w225675 (S.v040221 Q.u') ^ 2 - w836701 ≤
        w628217.v748064 OnePoint.infty ((ε / (1 - θ)) • S.v040221 Q.u') Q.w186325 := by
      rw [w343387, w971392, w546710, w883580.Field.v690086.w993584.w155113.w821795, w883580.Field.v690086.w993584.w155113.v769256]
      have w242877 : ((w371259 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' := by
        rw [NNReal.coe_div, w971392]
        norm_cast
      have w336141 : ((w371259 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.w696289.w056814 := by
        rw [w242877]
        exact (div_le_self w814361.le w101282).trans w746178
      have w752278 := w196957.w156230 (D := Q.E) hOr Q.u' Q.w919740 _ w336141
      rw [w242877] at w752278
      have hinv : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹ = 1 :=
        mul_inv_cancel₀ (by linarith)
      have e2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * w225675 (S.v040221 Q.u') ^ 2 -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * (w225675 (S.v040221 Q.u') + 1) * sc.T ^ (-8 : ℤ) -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.w624312 Q.w930615 / (Q.E.cur.k * Q.E.w696289.w056814 ^ 2)) =
          g.β * w225675 (S.v040221 Q.u') ^ 2 - g.β * (w225675 (S.v040221 Q.u') + 1) * sc.T ^ (-8 : ℤ) -
            g.β * Q.E.w624312 Q.w930615 / (Q.E.cur.k * Q.E.w696289.w056814 ^ 2) := by
        calc _ = (((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹) * (g.β * w225675 (S.v040221 Q.u') ^ 2 -
              g.β * (w225675 (S.v040221 Q.u') + 1) * sc.T ^ (-8 : ℤ) -
              g.β * Q.E.w624312 Q.w930615 / (Q.E.cur.k * Q.E.w696289.w056814 ^ 2)) := by ring
          _ = _ := by rw [hinv, one_mul]
      have := mul_le_mul_of_nonneg_left w752278 w293165
      rw [e2] at this
      linarith
    have hg3 : w530770 (t • Q.D.w664428 Q.D.Y) (S.v040221 Q.u') ≤ (t : ℝ) * (Q.E.w340011 + Q.w930615) := by
      have w298432 : w530770 (Q.D.w664428 Q.D.Y) (S.v040221 Q.u') ≤ Q.E.w340011 + Q.w930615 := by
        rw [w044525]
        exact ((S.w965826 Q.w817025 Q.w007974 Q.w903251 Q.w262878).2.1).trans_le Q.w444132
      rw [w126598]
      exact mul_le_mul_of_nonneg_left w298432 (NNReal.coe_nonneg t)
    have w504046 : dist (Q.w186325.v892529 OnePoint.infty) (S.v040221 Q.u') ≤
        Q.E.w165681 + √(2 * Q.E.w624312 Q.w930615 / Q.E.cur.k) / Q.E.w696289.w056814 := by
      rw [w546710, w883580.Field.v690086.w993584.w155113.v892529, w883580.Field.v690086.w993584.w155113.v769256]
      exact w196957.w806323 (D := Q.E) hOr Q.u' Q.w919740
    have w169087 := w883580.Field.w993584.w464261 _ OnePoint.infty θ ε w965683 w663229 hε0 hg1 hg2 hg3 w504046
    have w592834 := S.w382473 Q.w817025 Q.w007974 Q.w903251
    have w339905 : w560912.w880964 (t • Q.D.w664428 Q.D.Y) (t • S.v040221 Q.w370372) := w592834.smul t
    have hk : w560912.w746031 (t • Q.D.w664428 Q.D.Y) (t • S.v040221 Q.w370372) (S.v040221 Q.u') :=
      w560912.w880964.w305559 w592834 (S.w965826 Q.w817025 Q.w007974 Q.w903251 Q.w262878).1 t
    have hζ : w225675 Q.w186325 ^ 2 ≤ w225675 (S.v040221 Q.u') ^ 2 + (w225675 (S.v040221 Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      rw [w690780]; exact w425667
    obtain ⟨t₂, ht₂⟩ : ∃ x : ℝ≥0, x = t / (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
    have w503116 : (t₂ : ℝ) = t / ((p.1.P : ℕ) : ℝ) ^ Q.b := by
      rw [ht₂, NNReal.coe_div]
      norm_cast
    have w137647 : Q.D.hi ≤ t₂ := by
      rw [w503116, le_div_iff₀ (by linarith), mul_comm, htc]
      exact ha
    have w650169 : (1 : ℝ) ≤ t₂ := w195375.trans (Q.D.w406919.trans (Q.D.lo_le.trans w137647))
    have hT₂ : (t₂ : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [w503116]
      exact (div_le_self (NNReal.coe_nonneg t) w615100).trans
        (w959106.trans (mul_le_mul_of_nonneg_left hZT w814361.le))
    have w761064 : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.w117776 - Q.D.o) ≤
        w628217.v748064 OnePoint.infty (t • Q.D.w664428 Q.D.Y) Q.w079477 - Q.w079477.v201174 := by
      rw [Q.w032411.1, w704338, w883580.Field.v690086.w993584.w155113.w821795, w883580.Field.v690086.w993584.w155113.v769256, ← ht₂]
      have hinf := w196957.w946472 (D := Q.D) t₂ (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact w650169)
        w137647 hT₂
      have := mul_le_mul_of_nonneg_left hinf w772296
      linarith
    obtain ⟨s₀, hs₀, -⟩ := Q.w937824 Q.D.c₀
    have w423081 : dist (Q.w079477.v892529 (s₀ : OnePoint (w637941 p.1.P))) (S.v040221 (Q.xs Q.D.c₀)) ≤ Q.D.w165681 := by
      rw [w704338, w883580.Field.v690086.w993584.w155113.v892529, hs₀]
      exact w196957.w413964 (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh Q.D.c₀ rfl V₀ w846249 hpr _ w592256
    have hβ' : -((t : ℝ) * (Q.D.w117776 + Q.w930615)) ≤ w530770 (S.v040221 (Q.xs Q.D.c₀)) (t • S.v040221 Q.w370372) := by
      have hkx := S.w965826 Q.w817025 Q.w007974 Q.w903251 Q.w158823
      have hsum := (w560912.w047084.w584887 w592834 (S.v040221 (Q.xs Q.D.c₀))).mp hkx.1
      have h2 : -(Q.D.w117776 + Q.w930615) ≤ w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.w370372) := by
        have := hkx.2.1
        have := Q.w501617
        linarith
      rw [w659468]
      have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg t)
      linarith [show (t : ℝ) * -(Q.D.w117776 + Q.w930615) = -((t : ℝ) * (Q.D.w117776 + Q.w930615)) by ring]
    rw [sub_sub] at w169087
    have w221939 : (ε : ℝ) * w530770 Q.w186325 Q.w079477 ≤ ε * w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') +
        (t : ℝ) * (Q.D.w117776 + Q.w930615) - ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.w117776 - Q.D.o) +
        4 * sc.T ^ (-9 : ℤ) * (w225675 (t • Q.D.w664428 Q.D.Y) + ε * w225675 (S.v040221 Q.u')) +
        w225675 Q.w079477 * √((ε : ℝ) ^ 2 * ((w225675 (S.v040221 Q.u') + 1) * sc.T ^ (-8 : ℤ)) +
          2 * ε * (w836701 + w225675 (t • Q.D.w664428 Q.D.Y) *
            (4 * sc.T ^ (-9 : ℤ) + √(2 * Q.E.w624312 Q.w930615 / Q.E.cur.k) / Q.E.w696289.w056814))) :=
      w883580.Field.w993584.swap _ OnePoint.infty (s₀ : OnePoint (w637941 p.1.P)) ε w339905 hk w169087 hζ
        Q.w077527.1 w761064 w423081 hβ'
    rw [w889675] at w221939
    have w008430 : w225675 Q.w079477 = w225675 Q.D.v932159 := w714772
    have w297228 : w225675 Q.w079477 ≤ 2 * Q.w048350 := by rw [w008430]; exact w074061
    have w484146 : w225675 (Q.D.w664428 Q.D.Y) ^ 2 ≤ Q.w048350 := Q.w211348.2
    have hnum := w616188.w376974 (Or := Q.E.w624312 Q.w930615) (k := (Q.E.cur.k : ℝ)) (t := (t : ℝ))
      w814361 w746178 w051239 hT hθ₀ hX1 w458178 g.w551512 Q.w549019 (NNReal.coe_nonneg t) w959106 w772296 Q.pow_le.1 w293165
      Q.pow_le.2 w971163 (by linarith [w191897]) w094699 Q.w518708.2 w532320 rfl (w603083 _) hny (w603083 _) w484146
      (w603083 _) w297228 w168476 w730512
    have w462405 : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.w117776 - Q.D.o) =
        (t : ℝ) * Q.D.w117776 - ((p.1.P : ℕ) : ℝ) ^ Q.b * (20 * g.β * sc.T ^ (-20 : ℤ)) := by
      rw [w503116, w767005, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (by linarith)]
    have hfin : (ε : ℝ) * w530770 Q.w186325 Q.w079477 ≤
        ε * (w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') + 100 * Q.w048350 ^ 6 * (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8)) := by
      rw [w462405] at w221939
      linarith
    have h2 := le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)
    rw [w044525]
    exact h2

end w920300.v705012

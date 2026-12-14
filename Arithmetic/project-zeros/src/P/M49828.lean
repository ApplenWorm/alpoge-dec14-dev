module
public import P.M10488

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w756745

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p}


set_option maxHeartbeats 800000 in
theorem w715236 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    w530770 Q.w079477 Q.w186325 ≤ w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') +
      1000 * Q.w048350 ^ (1000 : ℝ) * (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w179835 : 0 < sc.T⁻¹ := inv_pos.mpr w404670
  have w833117 : sc.T⁻¹ ≤ 1 := by nlinarith [mul_inv_cancel₀ w404670.ne']
  have w795835 : sc.T ^ (-8 : ℤ) ≤ sc.T⁻¹ := w428386 w857782 (by norm_num)
  have w201966 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg w404670.le _
  have w081952 := Q.w589432
  have w019127 : (0 : ℝ) < Q.w048350 := by linarith
  have w195375 : 1 ≤ g.β := w452099 Q.D
  have w814361 : (0 : ℝ) < g.β := by linarith
  have w179725 : ∀ k : ℕ, k ≤ 1000 → Q.w048350 ^ k ≤ Q.w048350 ^ (1000 : ℝ) := fun k hk => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le w081952 (by exact_mod_cast hk)
  have w598403 : (0 : ℝ) ≤ Q.w048350 ^ (1000 : ℝ) := Real.rpow_nonneg w019127.le _
  have hZ2 : Q.w048350 ≤ Q.w048350 ^ 2 := by nlinarith
  have w344251 : Q.w048350 ^ 2 ≤ Q.w048350 ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hZ2 w019127.le]
  have w434608 : Q.w048350 ^ 3 ≤ Q.w048350 ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left w344251 w019127.le]
  obtain ⟨hy2, -, hu2⟩ := Q.w847700
  have w392273 := Q.w211348.1
  have hy0 := w603083 (S.v040221 (Q.xs Q.D.c₀))
  have hu0 := w603083 (S.v040221 Q.u')
  have hF0 := w603083 (S.w664428 Q.D.w696289.X)
  have w687878 : w225675 (S.v040221 (Q.xs Q.D.c₀)) ≤ Q.w048350 := w569367 hy0 w019127.le (by linarith)
  have w862832 : w225675 (S.v040221 Q.u') ≤ Q.w048350 := w569367 hu0 w019127.le (by linarith)
  have w707145 : w225675 (S.w664428 Q.D.w696289.X) ≤ Q.w048350 := w569367 hF0 w019127.le (by linarith)
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.w486850, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, w846249, hpr, hx⟩ := Q.w265822 Q.D.c₀
  have w887064 := Q.D.w075954 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ w846249 hpr _ hx
  have w527486 := Q.E.w008731 Q.u' Q.w919740
  have hyT : (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.w048350 * sc.T⁻¹ :=
    mul_le_mul (by linarith) w795835 w201966 (by linarith)
  have w070823 : (w225675 (S.v040221 Q.u') + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.w048350 * sc.T⁻¹ :=
    mul_le_mul (by linarith) w795835 w201966 (by linarith)
  have w658307 := mul_le_mul_of_nonneg_left w833117 (by linarith : (0 : ℝ) ≤ 2 * Q.w048350)
  have w013085 : w225675 Q.w079477 ≤ 2 * Q.w048350 := by
    rw [(Q.w793004 (S.v040221 Q.u')).1]
    exact w569367 (w603083 _) (by linarith) (by nlinarith)
  have w673811 : w225675 Q.w186325 ≤ 2 * Q.w048350 := by
    rw [(Q.w793004 (S.v040221 Q.u')).2.1]
    exact w569367 (w603083 _) (by linarith) (by nlinarith)
  rcases le_or_gt 1 (Q.w930615 + sc.T⁻¹) with hδ | hδ
  · have hc1 := w904492.w628217.w024730 Q.w079477 Q.w186325 OnePoint.infty
    have w009678 := (abs_le.mp (w248048 (Q.w079477.v892529 OnePoint.infty) (Q.w186325.v892529 OnePoint.infty))).2
    rw [w904492.w628217.w528274, w904492.w628217.w528274] at w009678
    have hc3 := mul_le_mul w013085 w673811 (w603083 _) (by linarith)
    have w148024 := (abs_le.mp (w248048 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u'))).1
    have w377287 := mul_le_mul w687878 w862832 hu0 w019127.le
    have w833170 : (1 : ℝ) ≤ (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hδ (by norm_num)
    have w704080 := mul_le_mul_of_nonneg_left w833170 (mul_nonneg (by norm_num) w598403 : (0 : ℝ) ≤ 1000 * Q.w048350 ^ (1000 : ℝ))
    have w139572 := w179725 2 (by norm_num)
    linarith
  obtain ⟨δ, w285423⟩ : ∃ d : ℝ, d = Q.w930615 + sc.T⁻¹ := ⟨_, rfl⟩
  rw [← w285423] at hδ ⊢
  have w965683 := Q.w960454
  have w522544 : 0 < δ := by rw [w285423]; linarith
  have w801081 : Q.w930615 ≤ δ := by rw [w285423]; linarith
  have w668389 : sc.T⁻¹ ≤ δ := by rw [w285423]; linarith
  obtain ⟨r, hrd⟩ : ∃ x : ℝ, x = √δ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact Real.sqrt_nonneg _
  have w367731 : r ^ 2 = δ := by rw [hrd]; exact Real.sq_sqrt w522544.le
  have hr1 : r ≤ 1 := by nlinarith only [w367731, hδ, hr0]
  have hδr : δ ≤ r := by nlinarith only [w367731, hr1, hr0]
  have w128653 : r ≤ δ ^ ((1 : ℝ) / 8) := by
    rw [hrd, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge w522544 hδ.le (by norm_num)
  have w458178 : 0 < g.η := g.w890138
  obtain ⟨e, hed⟩ : ∃ x : ℝ, x = Real.exp (-g.η) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [hed]; exact Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [hed]; have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
  have w284325 : e * (1 + g.η) ≤ 1 := by
    rw [hed]
    calc Real.exp (-g.η) * (1 + g.η) ≤ Real.exp (-g.η) * Real.exp g.η :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp g.η]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have w010039 : 1 ≤ g.η * Q.w048350 := by
    have h := mul_le_mul_of_nonneg_left Q.w549019 w458178.le
    rwa [mul_inv_cancel₀ w458178.ne'] at h
  have w126279 : g.η ≤ 2 * (1 - e) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) (by linarith [Q.w536597] : (0 : ℝ) ≤ 1 - g.η)]
  have w605702 : 1 ≤ 2 * Q.w048350 * (1 - e) := by linarith [mul_le_mul_of_nonneg_left w126279 w019127.le]
  have w740422 : 0 < 1 - e := by nlinarith only [w605702, w019127]
  obtain ⟨w497977, w813494⟩ : ∃ x : ℝ, x = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have w615100 : 1 ≤ w497977 := by rw [w813494]; exact one_le_pow₀ hP1
  have w422724 := Q.pow_le.2
  have w293165 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by positivity
  obtain ⟨M, w588167⟩ : ∃ x : ℝ, x = w497977 * g.β := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [w588167]; exact one_le_mul_of_one_le_of_one_le w615100 w195375
  have w646646 : 0 ≤ M := by linarith
  have w374835 : g.β ≤ M := by rw [w588167]; exact le_mul_of_one_le_left w814361.le w615100
  have w379503 : w601805 Q = (1 - e) * M := by unfold w601805; rw [← hed, ← w813494, w588167]
  have w401429 : w743629 Q = e * (w497977 * Q.D.lo) := by unfold w743629; rw [← hed, ← w813494]
  have w880922 : 0 < w601805 Q := by rw [w379503]; exact mul_pos w740422 (by linarith)
  have w638862 : w601805 Q ≤ M := by rw [w379503]; exact mul_le_of_le_one_left w646646 (by linarith)
  have w921392 : M ≤ 2 * Q.w048350 * w601805 Q := by rw [w379503]; linarith [mul_le_mul_of_nonneg_right w605702 w646646]
  have w475534 : Q.D.lo ≤ g.β * Q.w048350 := Q.D.lo_le.trans Q.w518708.1
  have w971163 : 0 < Q.D.lo := by linarith [Q.D.w406919]
  have w635288 : 0 ≤ w743629 Q := by rw [w401429]; exact mul_nonneg he0.le (mul_nonneg (by linarith) w971163.le)
  have w368569 : w743629 Q ≤ M * Q.w048350 := by
    rw [w401429]
    have a := mul_le_mul_of_nonneg_left w475534 (by linarith : (0 : ℝ) ≤ w497977)
    have b : 0 ≤ w497977 * Q.D.lo := mul_nonneg (by linarith) w971163.le
    have c := mul_le_of_le_one_left b he1
    rw [w588167]; linarith
  have w247374 : w743629 Q ≤ M * Q.w048350 ^ 3 :=
    w368569.trans (mul_le_mul_of_nonneg_left (hZ2.trans w344251) w646646)
  have w787238 : sc.T ^ (-20 : ℤ) ≤ δ := (w428386 w857782 (by norm_num)).trans w668389
  have w102513 : sc.T ^ (-9 : ℤ) ≤ δ := (w428386 w857782 (by norm_num)).trans w668389
  have w802001 : (0 : ℝ) ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg w404670.le _
  have w222506 : (0 : ℝ) ≤ sc.T ^ (-9 : ℤ) := zpow_nonneg w404670.le _
  have w767005 : Q.D.o ≤ 20 * g.β * δ := by
    unfold w196957.o; exact mul_le_mul_of_nonneg_left w787238 (by linarith)
  have w897846 : Q.E.o ≤ 20 * g.β * δ := by
    unfold w196957.o; exact mul_le_mul_of_nonneg_left w787238 (by linarith)
  have w809025 : 0 ≤ Q.D.o := by unfold w196957.o; exact mul_nonneg (by linarith) w802001
  have w296309 : 0 ≤ Q.E.o := by unfold w196957.o; exact mul_nonneg (by linarith) w802001
  have w887129 : Q.D.w165681 ≤ 4 * δ := by
    unfold w196957.w165681; exact mul_le_mul_of_nonneg_left w102513 (by norm_num)
  have w818416 : Q.E.w165681 ≤ 4 * δ := by
    unfold w196957.w165681; exact mul_le_mul_of_nonneg_left w102513 (by norm_num)
  have w537482 : 0 ≤ Q.D.w165681 := by unfold w196957.w165681; exact mul_nonneg (by norm_num) w222506
  have w122121 : w821837 Q ≤ 2 * Q.w048350 * δ := by
    unfold w821837; exact hyT.trans (mul_le_mul_of_nonneg_left w668389 (by linarith))
  have w156899 : w082904 Q ≤ 23 * M * Q.w048350 * δ := by
    unfold w082904
    rw [← w813494]
    have hX : Q.D.o + Q.D.lo * Q.w930615 + g.β * (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤
        23 * g.β * Q.w048350 * δ := by
      have a := mul_le_mul w475534 w801081 w965683 (mul_nonneg w814361.le w019127.le)
      have b : g.β * ((w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) ≤ g.β * (2 * Q.w048350 * δ) :=
        mul_le_mul_of_nonneg_left (hyT.trans (mul_le_mul_of_nonneg_left w668389 (by linarith))) w814361.le
      have c := mul_le_mul_of_nonneg_left w081952 (by positivity : (0 : ℝ) ≤ 20 * g.β * δ)
      linarith
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ w497977)
    rw [w588167]; linarith
  have w730512 : w990458 Q ≤ 27 * M * Q.w048350 ^ 2 * δ := by
    unfold w990458
    have a := mul_le_mul w368569 w707145 hF0 (mul_nonneg w646646 w019127.le)
    have b := mul_le_mul a w887129 w537482 (mul_nonneg (mul_nonneg w646646 w019127.le) w019127.le)
    have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ 23 * M * δ)
    linarith
  have w687105 : w730002 Q ≤ 6 * Q.w048350 * r := by
    unfold w730002
    have w106705 := Q.E.w696289.w163821
    have w847779 : 0 < Q.E.w696289.w056814 := by linarith
    have w198704 : 0 ≤ Q.E.hi := by linarith [Q.E.w406919, Q.E.lo_le]
    have w966046 : 0 ≤ Q.E.hi * Q.w930615 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) :=
      add_nonneg (mul_nonneg w198704 w965683) (mul_nonneg (mul_nonneg w814361.le (sq_nonneg _)) w201966)
    have w755456 : Q.E.hi * Q.w930615 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) ≤ 2 * g.β * Q.w048350 ^ 2 * δ := by
      have a := mul_le_mul Q.w518708.2 w801081 w965683 (mul_nonneg w814361.le w019127.le)
      have b := mul_le_mul_of_nonneg_left (w883616 w857782) w814361.le
      have w583709 := mul_le_mul_of_nonneg_left w668389 w814361.le
      have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ g.β * δ)
      have d := mul_le_mul_of_nonneg_left (w081952.trans hZ2) (by positivity : (0 : ℝ) ≤ g.β * δ)
      linarith
    have w949562 : 2 * Q.E.w624312 Q.w930615 / (Q.E.cur.k : ℝ) ≤
        2 * Q.E.w696289.w056814 * (Q.E.hi * Q.w930615 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) := by
      unfold w196957.w624312
      rcases eq_or_ne (Q.E.cur.k : ℝ) 0 with hk | hk
      · rw [hk, div_zero]; exact mul_nonneg (by linarith) w966046
      · exact le_of_eq (by rw [div_eq_iff hk]; ring)
    have w660186 : 2 * Q.E.w696289.w056814 * (Q.E.hi * Q.w930615 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) ≤
        (2 * Q.w048350 * r * Q.E.w696289.w056814) ^ 2 := by
      have a := mul_le_mul_of_nonneg_left w755456 (by linarith : (0 : ℝ) ≤ 2 * Q.E.w696289.w056814)
      have b := mul_le_mul_of_nonneg_left w106705 (by positivity : (0 : ℝ) ≤ 4 * Q.E.w696289.w056814 * Q.w048350 ^ 2 * δ)
      have e : (2 * Q.w048350 * r * Q.E.w696289.w056814) ^ 2 = 4 * Q.E.w696289.w056814 * Q.w048350 ^ 2 * δ * Q.E.w696289.w056814 := by
        rw [← w367731]; ring
      linarith
    have hsq : √(2 * Q.E.w624312 Q.w930615 / (Q.E.cur.k : ℝ)) ≤ 2 * Q.w048350 * r * Q.E.w696289.w056814 :=
      (Real.sqrt_le_sqrt (w949562.trans w660186)).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w019127.le) hr0) w847779.le))
    have w157548 : √(2 * Q.E.w624312 Q.w930615 / (Q.E.cur.k : ℝ)) / Q.E.w696289.w056814 ≤ 2 * Q.w048350 * r := by
      rw [div_le_iff₀ w847779]; exact hsq
    have h3 := mul_le_mul_of_nonneg_right w081952 hr0
    linarith
  have w196670 : w601805 Q ^ 2 * w821837 Q + 2 * w601805 Q * w990458 Q ≤ (11 * Q.w048350 ^ 2 * r * w601805 Q) ^ 2 := by
    have hε0 := w880922.le
    have a := mul_le_mul_of_nonneg_left w122121 (sq_nonneg (w601805 Q))
    have b := mul_le_mul_of_nonneg_left w730512 (by linarith : 0 ≤ 2 * w601805 Q)
    have c := mul_le_mul_of_nonneg_left w921392 (by positivity : (0 : ℝ) ≤ 2 * w601805 Q * 27 * Q.w048350 ^ 2 * δ)
    have hq : (0 : ℝ) ≤ δ * w601805 Q ^ 2 := by positivity
    have d1 := mul_le_mul_of_nonneg_right ((hZ2.trans w344251).trans w434608) hq
    have d2 := mul_le_mul_of_nonneg_right w434608 hq
    have d3 : (0 : ℝ) ≤ Q.w048350 ^ 4 * (δ * w601805 Q ^ 2) := by positivity
    have e : (11 * Q.w048350 ^ 2 * r * w601805 Q) ^ 2 = 121 * (Q.w048350 ^ 4 * (δ * w601805 Q ^ 2)) := by rw [← w367731]; ring
    linarith
  have w977415 : √(w601805 Q ^ 2 * w821837 Q + 2 * w601805 Q * w990458 Q) ≤ 11 * Q.w048350 ^ 2 * r * w601805 Q :=
    (Real.sqrt_le_sqrt w196670).trans_eq (Real.sqrt_sq (by positivity))
  have w424931 := w363571 Q hb
  have t1 : w743629 Q * Q.w930615 ≤ M * Q.w048350 ^ 3 * r :=
    mul_le_mul w247374 (w801081.trans hδr) w965683 (by positivity)
  have t2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o ≤ 20 * (M * Q.w048350 ^ 3 * r) := by
    have a := mul_le_mul w422724 w897846 w296309 (by positivity)
    have b := mul_le_mul w374835 hδr w522544.le w646646
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 20 * Q.w048350 ^ 3)
    linarith
  have hA : w743629 Q * w225675 (S.w664428 Q.D.w696289.X) + w601805 Q * w225675 (S.v040221 (Q.xs Q.D.c₀)) ≤ 2 * M * Q.w048350 ^ 2 := by
    have a := mul_le_mul w368569 w707145 hF0 (mul_nonneg w646646 w019127.le)
    have b := mul_le_mul w638862 w687878 hy0 w646646
    have c := mul_le_mul_of_nonneg_left hZ2 w646646
    linarith
  have w671926 : 0 ≤ w743629 Q * w225675 (S.w664428 Q.D.w696289.X) + w601805 Q * w225675 (S.v040221 (Q.xs Q.D.c₀)) :=
    add_nonneg (mul_nonneg w635288 hF0) (mul_nonneg w880922.le hy0)
  have w823203 := mul_le_mul w687105 hA w671926 (by positivity : (0 : ℝ) ≤ 6 * Q.w048350 * r)
  have w748634 := mul_le_mul w673811 w977415 (Real.sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * Q.w048350)
  have u1 := mul_le_mul_of_nonneg_right w921392 (by positivity : (0 : ℝ) ≤ Q.w048350 ^ 3 * r)
  have w780697 := mul_le_mul_of_nonneg_right w434608 (mul_nonneg hr0 w880922.le)
  have key : w601805 Q * w530770 Q.w079477 Q.w186325 ≤ w601805 Q * (w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') + 88 * (Q.w048350 ^ 4 * r)) := by
    linarith only [w424931, t1, t2, w823203, w748634, u1, w780697]
  have hfin := le_of_mul_le_mul_left key w880922
  have f1 := mul_le_mul (w179725 4 (by norm_num)) w128653 hr0 w598403
  have f2 : (0 : ℝ) ≤ Q.w048350 ^ (1000 : ℝ) * δ ^ ((1 : ℝ) / 8) := mul_nonneg w598403 (Real.rpow_nonneg w522544.le _)
  linarith only [hfin, f1, f2]

end w756745

theorem w359095 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] (N : ℕ) [NeZero N]
    (w340002 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (w340002 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : v916385 w.toExt)
    (p : v921748 L) (S : w379801 w.tov166225 cp p) (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) →
    w530770 Q.w079477 Q.w186325 ≤ w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') + K * Q.w048350 ^ K * (Q.w930615 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro w sc g c σ₀ _ _ w743383 w700772 _ _ _ _ N _ w340002 _ C _ _ cp p S Q hb
  exact w756745.w715236 Q hb

end w920300.v705012

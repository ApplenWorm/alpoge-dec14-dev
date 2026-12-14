module
public import P.M49040
public import P.M79310
public import P.M26011
public import P.M87147
public import P.M58795
public import P.M82098
public import P.M40657
public import P.M91942
public import P.M59763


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

def w743629 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S) : ℝ :=
  Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)

def w601805 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S) : ℝ :=
  (1 - Real.exp (-g.η)) * (((p.1.P : ℕ) : ℝ) ^ Q.b * g.β)

def w821837 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S) : ℝ :=
  (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)

def w082904 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S) : ℝ :=
  ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.w930615 + g.β * (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))

def w990458 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S) : ℝ :=
  w082904 Q + w743629 Q * w225675 (S.w664428 Q.D.w696289.X) * Q.D.w165681

def w730002 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S) : ℝ :=
  Q.E.w165681 + √(2 * Q.E.w624312 Q.w930615 / Q.E.cur.k) / Q.E.w696289.w056814

theorem w972818 (P : Nat.Primes) (j : ℕ) :
    (w035765 P).up j ((0 : w637941 P) : OnePoint (w637941 P)) = ((0 : w637941 P) : OnePoint (w637941 P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := w883580.Field.w993584.w149437 (K := w637941 P) (p := (P : ℕ)) j (0 : w637941 P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem v769256 (P : Nat.Primes) (j : ℕ) : (w035765 P).up j OnePoint.infty = OnePoint.infty := rfl

theorem w588744 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S) (s : OnePoint (w637941 p.1.P)) :
    Q.w079477.v892529 s = Q.D.v932159.v892529 ((w035765 p.1.P).up Q.b s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact w883580.Field.w993584.w776245 (K := w637941 p.1.P) (p := (p.1.P : ℕ)) Q.b Q.D.v932159 s

theorem w161267 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S) (s : OnePoint (w637941 p.1.P)) :
    Q.w186325.v892529 s = Q.E.v932159.v892529 ((w035765 p.1.P).up Q.b' s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact w883580.Field.w993584.w776245 (K := w637941 p.1.P) (p := (p.1.P : ℕ)) Q.b' Q.E.v932159 s

theorem w452099 (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S) : 1 ≤ g.β :=
  (one_le_pow₀ (by linarith [sc.w487912] : (1 : ℝ) ≤ sc.T)).trans D.w654594.1.2.2.2.1

theorem w428386 {T : ℝ} (hT : 1 ≤ T) {k : ℤ} (hk : 1 ≤ k) : T ^ (-k) ≤ T⁻¹ := by
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hT (by omega)

theorem w883616 {T : ℝ} (hT : 1 ≤ T) : T ^ 2 * T ^ (-8 : ℤ) ≤ T⁻¹ := by
  have w404670 : T ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
  have h : T ^ 2 * T ^ (-8 : ℤ) = T ^ (-6 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ w404670]
    norm_num
  rw [h]
  exact w428386 hT (by norm_num)

theorem w569367 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem w363571 (Q : w606507 w sc g c σ₀ w743383 w700772 N w340002 C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    w601805 Q * w530770 Q.w079477 Q.w186325 ≤ w601805 Q * w530770 (S.v040221 (Q.xs Q.D.c₀)) (S.v040221 Q.u') +
      (w743629 Q * Q.w930615 + ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o) +
      w730002 Q * (w743629 Q * w225675 (S.w664428 Q.D.w696289.X) + w601805 Q * w225675 (S.v040221 (Q.xs Q.D.c₀))) +
      w225675 Q.w186325 * √(w601805 Q ^ 2 * w821837 Q + 2 * w601805 Q * w990458 Q) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w195375 : 1 ≤ g.β := w452099 Q.D
  have w458178 : 0 < g.η := g.w890138
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hPb : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
  have w446130 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
  have hlo : g.β ≤ Q.D.lo := Q.D.w406919
  have w971163 : 0 < Q.D.lo := by linarith
  have w795835 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have w767005 : 0 ≤ Q.D.o := by
    unfold w196957.o
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (zpow_nonneg (by linarith) _)
  obtain ⟨θ, w103763⟩ : ∃ t : ℝ≥0, (t : ℝ) = Real.exp (-g.η) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  obtain ⟨w243092, w577142⟩ : ∃ t : ℝ≥0, (t : ℝ) = Q.D.lo := ⟨⟨_, w971163.le⟩, rfl⟩
  obtain ⟨w791763, w872332⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨_, by linarith⟩, rfl⟩
  obtain ⟨w369169, w773064⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  obtain ⟨w030587, w525324⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  have w336965 : (w369169 : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b := by rw [w773064]; norm_cast
  have w686874 : (w030587 : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b' := by rw [w525324]; norm_cast
  have w965683 : 0 < θ := by rw [← NNReal.coe_pos, w103763]; exact Real.exp_pos _
  have w663229 : θ < 1 := by
    rw [← NNReal.coe_lt_coe, w103763, NNReal.coe_one]; have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith); rwa [Real.exp_zero] at h
  have w592488 : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr w965683).ne'
  have w912229 : 0 < w369169 := by rw [← NNReal.coe_pos, w336965]; linarith
  have w140196 : 0 < w030587 := by rw [← NNReal.coe_pos, w686874]; linarith
  have w646744 : 0 < w791763 := by rw [← NNReal.coe_pos, w872332]; linarith
  obtain ⟨s, hs⟩ : ∃ t : ℝ≥0, t = θ * (w369169 * w243092) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ t : ℝ≥0, t = (1 - θ) * (w369169 * w791763) := ⟨_, rfl⟩
  have w890153 : (s : ℝ) = w743629 Q := by
    unfold w743629; rw [hs, NNReal.coe_mul, NNReal.coe_mul, w103763, w336965, w577142]
  have w168476 : (ε : ℝ) = w601805 Q := by
    unfold w601805
    rw [hε, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub w663229.le, NNReal.coe_one, w103763, w336965, w872332]
  have hε0 : 0 < ε := by rw [hε]; exact mul_pos (tsub_pos_of_lt w663229) (mul_pos w912229 w646744)
  have w660000 : Q.D.v749107 Q.D.c₀ = ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) := by
    unfold w196957.v749107; rw [Q.D.w486850, _root_.smul_zero, map_zero]
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.w486850, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, w846249, hpr, hx⟩ := Q.w265822 Q.D.c₀
  have w212016 : w560912.w880964 (S.w664428 Q.D.w696289.X) (S.v040221 Q.w974855) := w920300.w379801.w382473 S Q.w555307 Q.w377020 Q.w161034
  have hkx := w920300.w379801.w965826 S Q.w555307 Q.w377020 Q.w161034 Q.w298576
  have hku := w920300.w379801.w965826 S Q.w555307 Q.w377020 Q.w161034 Q.w563679
  have h1 : (s : ℝ) * (Q.D.w340011 + Q.w930615) / θ - w082904 Q ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (θ⁻¹ • (s • S.w664428 Q.D.w696289.X)) Q.w079477 := by
    have he : θ⁻¹ • (s • S.w664428 Q.D.w696289.X) = w369169 • (w243092 • S.w664428 Q.D.w696289.X) := by
      rw [smul_smul, smul_smul, hs, ← mul_assoc, inv_mul_cancel₀ w965683.ne', one_mul]
    rw [he, w773064, (Q.w932965 _ _).1, w972818]
    have hc : (w243092 : ℝ) * Q.D.w340011 - Q.D.o ≤
        w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (w243092 • S.w664428 Q.D.w696289.X) Q.D.v932159 :=
      Q.D.w179061 w243092 (by rw [w577142])
    have w743125 : (s : ℝ) * (Q.D.w340011 + Q.w930615) / θ = ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.lo * (Q.D.w340011 + Q.w930615)) := by
      rw [div_eq_iff w592488, hs, NNReal.coe_mul, NNReal.coe_mul, w336965, w577142]; ring
    rw [w743125]
    rw [w577142] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have w911673 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (g.β * (w225675 (S.v040221 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith [w603083 (S.v040221 (Q.xs Q.D.c₀))])) w795835)
    unfold w082904
    linarith
  have w441559 : ε / (1 - θ) = w369169 * w791763 := by
    rw [hε]; exact mul_div_cancel_left₀ _ (tsub_pos_of_lt w663229).ne'
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * w225675 (S.v040221 (Q.xs Q.D.c₀)) ^ 2 - w082904 Q ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) ((ε / (1 - θ)) • S.v040221 (Q.xs Q.D.c₀)) Q.w079477 := by
    rw [w441559, NNReal.coe_mul, w336965, w872332, mul_smul, w773064, (Q.w932965 _ _).1, w972818]
    have hc := Q.D.w573146 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ w846249 hpr (Q.xs Q.D.c₀) hx w791763
      (by rw [w872332]; exact Q.D.w696289.w163821)
    rw [w660000, w872332] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have w911673 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.w930615) :=
      mul_nonneg (by linarith) (add_nonneg w767005 (mul_nonneg w971163.le Q.w960454))
    unfold w082904
    linarith
  have h3 : w530770 (s • S.w664428 Q.D.w696289.X) (S.v040221 (Q.xs Q.D.c₀)) ≤ (s : ℝ) * (Q.D.w340011 + Q.w930615) := by
    rw [w126598, w044525, hkx.2.1]
    exact mul_le_mul_of_nonneg_left Q.w413353 s.2
  have h4 : dist (Q.w079477.v892529 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P))) (S.v040221 (Q.xs Q.D.c₀)) ≤ Q.D.w165681 := by
    rw [w588744, w972818, ← w660000]
    exact Q.D.w413964 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ w846249 hpr _ hx
  have w169087 := w883580.Field.w993584.w464261 (p.1.P : ℕ) ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) θ ε w965683 w663229 hε0
    h1 h2 h3 h4
  have w166839 : (ε : ℝ) * w225675 (S.v040221 (Q.xs Q.D.c₀)) ^ 2 - w990458 Q ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (s • S.w664428 Q.D.w696289.X ⊞₂ ε • S.v040221 (Q.xs Q.D.c₀)) Q.w079477 -
        w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (s • S.w664428 Q.D.w696289.X) Q.w079477 := by
    have hle : (ε : ℝ) * w225675 (S.v040221 (Q.xs Q.D.c₀)) ^ 2 - w990458 Q ≤
        (ε : ℝ) * w225675 (S.v040221 (Q.xs Q.D.c₀)) ^ 2 - w082904 Q - w225675 (s • S.w664428 Q.D.w696289.X) * Q.D.w165681 := by
      rw [w889675]
      unfold w990458
      rw [← w890153]
      linarith
    exact hle.trans w169087
  have hζ : w225675 Q.w079477 ^ 2 ≤ w225675 (S.v040221 (Q.xs Q.D.c₀)) ^ 2 + w821837 Q := by
    rw [(Q.w793004 (S.v040221 Q.u')).1]
    unfold w821837
    exact Q.D.w075954 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ w846249 hpr _ hx
  obtain ⟨t, ht⟩ : ∃ u : ℝ≥0, u = s / w030587 := ⟨_, rfl⟩
  have hst : s = w030587 * t := by rw [ht, mul_div_assoc', eq_div_iff w140196.ne', mul_comm]
  have htc : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (t : ℝ) = (s : ℝ) := by rw [hst, NNReal.coe_mul, w686874]
  have w401429 : (s : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) := w890153
  have w672848 : Q.E.hi ≤ t := by
    have h := hb
    rw [← w401429, ← htc] at h
    exact le_of_mul_le_mul_left h (by linarith)
  have w038255 : (1 : ℝ) ≤ t := le_trans (w195375.trans (Q.E.w406919.trans Q.E.lo_le)) w672848
  have w082701 : (t : ℝ) ≤ s := by
    rw [← htc]; exact le_mul_of_one_le_left t.2 w446130
  have w862527 : (s : ℝ) ≤ g.β * Q.w048350 := by
    rw [w401429]
    have w534937 : Real.exp (-g.η) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
    have ha : ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi :=
      mul_le_mul_of_nonneg_left Q.D.lo_le (by linarith)
    have hc : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo := mul_nonneg (by linarith) w971163.le
    have hd := mul_le_of_le_one_left hc w534937
    linarith [Q.w825179.1]
  have hZT : Q.w048350 ≤ sc.T ^ 2 := by
    have h := Q.w858998
    have h' : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h'
    linarith
  have htT : (t : ℝ) ≤ g.β * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZT (by linarith : (0 : ℝ) ≤ g.β)
    linarith
  have hcz : (t : ℝ) * Q.E.w117776 - Q.E.o ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (t • S.w664428 Q.D.w696289.X) Q.E.v932159 - Q.E.v932159.v201174 := by
    have h := Q.E.w532773 t (by exact_mod_cast w038255) w672848 htT
    rw [Q.X_eq] at h
    exact h
  have w761064 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.w117776 - Q.E.o) ≤
      w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (s • S.w664428 Q.D.w696289.X) Q.w186325 - Q.w186325.v201174 := by
    rw [hst, mul_smul, w525324, (Q.w932965 _ _).2, w972818, Q.w032411.2]
    have := mul_le_mul_of_nonneg_left hcz (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b')
    linarith
  obtain ⟨V₁, hV₁, w668570, hx₁⟩ := Q.w713545 Q.v₁
  have w329735 := w668570
  rw [← Q.w691220] at w329735
  have w423081 : dist (Q.w186325.v892529 OnePoint.infty) (S.v040221 Q.u') ≤ w730002 Q := by
    rw [w161267, v769256]
    exact Q.E.w806323 (fun q hq => Q.E.w417618 Q.v₁ V₁ hV₁ w329735 (Q.us Q.v₁) hx₁ Q.w930615
      Q.w960454 Q.w026093 q hq) Q.u' Q.w919740
  have hβ' : -((s : ℝ) * (Q.E.w117776 + Q.w930615)) ≤ w530770 (S.v040221 Q.u') (s • S.v040221 Q.w974855) := by
    have hsum := (w212016.w584887 (S.v040221 Q.u')).1 hku.1
    have hip : w530770 (S.v040221 Q.u') (S.w664428 Q.D.w696289.X) ≤ Q.E.w117776 + Q.w930615 := by rw [hku.2.1]; exact Q.w712720
    have h7 : w530770 (S.v040221 Q.u') (S.v040221 Q.w974855) = -w530770 (S.v040221 Q.u') (S.w664428 Q.D.w696289.X) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [w659468, h7, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hip s.2
  have w221939 := w883580.Field.w993584.swap (p.1.P : ℕ) ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) OnePoint.infty ε
    (w212016.smul s) (w560912.w880964.w305559 w212016 hkx.1 s) w166839 hζ Q.w077527.2 w761064 w423081 hβ'
  have key : (ε : ℝ) * w530770 Q.w079477 Q.w186325 ≤ (ε : ℝ) * w530770 (S.v040221 Q.u') (S.v040221 (Q.xs Q.D.c₀)) +
      (s : ℝ) * (Q.E.w117776 + Q.w930615) - ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.w117776 - Q.E.o) +
      w730002 Q * (w225675 (s • S.w664428 Q.D.w696289.X) + (ε : ℝ) * w225675 (S.v040221 (Q.xs Q.D.c₀))) +
      w225675 Q.w186325 * √((ε : ℝ) ^ 2 * w821837 Q + 2 * (ε : ℝ) * w990458 Q) := w221939
  rw [w889675, w044525 (S.v040221 Q.u')] at key
  rw [← w168476, ← w890153]
  have w904298 : (s : ℝ) * Q.E.w117776 = ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.w117776) := by rw [← htc]; ring
  linarith

end w756745

end w920300.v705012

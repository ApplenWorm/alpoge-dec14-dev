module
public import P.M24467
public import P.M52190
public import P.M48366
public import P.M08298
import P.M28661
import P.M94947
import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w206120

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w689107 (q q' : ℕ) [NeZero q] [NeZero q'] :
    v527728 (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w222341 {sc : w816080} (hT : w648824.w841544 sc) {dA d D' : ℝ} (w143579 : dA ≤ 2 * w648824.v670591 sc 2) (w579870 : 0 ≤ d)
    (w008639 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2 +
      4 * w648824.v670591 sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2) + 4 * w648824.v670591 sc 3 ^ 2) :
    dA + d ≤ w648824.v670591 sc 4 := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w404670
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  set u : ℝ := sc.T ^ (1 / 8100 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow w857782 (by norm_num)
  have hu0 : 0 < u := by linarith
  have w462571 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 8100) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]
    congr 1
    ring
  have h2 : w648824.v670591 sc 2 = (u ^ 900)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold w648824.v670591
    norm_num
  have h3 : w648824.v670591 sc 3 = (u ^ 300)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold w648824.v670591
    norm_num
  have h4 : w648824.v670591 sc 4 = (u ^ 100)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold w648824.v670591
    norm_num
  have w715732 : sc.T ^ (1 / 100 : ℝ) = u ^ 81 := by
    rw [← w462571]
    norm_num
  have w000959 : sc.T = u ^ 8100 := by
    rw [← w462571]
    norm_num
  have w911673 : (6 : ℝ) ≤ u ^ 9 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 9) ^ 900 ≤ 6 ^ 900 := pow_le_pow_left₀ (by positivity) hlt.le 900
    have w694113 : (6 : ℝ) ^ 900 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have w414016 : sc.T < sc.T :=
      calc sc.T = u ^ 8100 := w000959
        _ = (u ^ 9) ^ 900 := by rw [← pow_mul]
        _ ≤ 6 ^ 900 := e1
        _ < 10 ^ 5000 := w694113
        _ ≤ sc.T := w404670
    exact lt_irrefl _ w414016
  set a : ℝ := (u ^ 109)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have w158765 : a ^ 2 = (u ^ 218)⁻¹ := by rw [ha, inv_pow, ← pow_mul]
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2) ≤ 2 * u ^ 81 := by
    have w750152 : D' ^ 2 ≤ (u ^ 81) ^ 2 := pow_le_pow_left₀ w008639 (by rwa [w715732] at hD') 2
    have hs1 : sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2 ≤ 1 := by
      rw [w715732, h2, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    have w009603 : 1 ≤ u ^ 81 := one_le_pow₀ hu1
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2) ≤ √((2 * u ^ 81) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = 2 * u ^ 81 := Real.sqrt_sq (by positivity)
  have t1 : sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2 ≤ a ^ 2 := by
    rw [w715732, h2, w158765, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    exact hinv 819 218 (by norm_num)
  have t2 : 4 * w648824.v670591 sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2) ≤ 8 * a ^ 2 := by
    have e1 : w648824.v670591 sc 3 * (2 * u ^ 81) = 2 * (u ^ 219)⁻¹ := by
      rw [h3, show u ^ 300 = u ^ 219 * u ^ 81 by ring, mul_inv]
      field_simp
    have e2 : (u ^ 219)⁻¹ ≤ a ^ 2 := by
      rw [w158765]
      exact hinv 219 218 (by norm_num)
    have w694113 : 0 ≤ w648824.v670591 sc 3 := by rw [h3]; positivity
    have := mul_le_mul_of_nonneg_left hsq w694113
    nlinarith
  have w823203 : 4 * w648824.v670591 sc 3 ^ 2 ≤ 4 * a ^ 2 := by
    have e2 : w648824.v670591 sc 3 ≤ a := by rw [h3, ha]; exact hinv 300 109 (by norm_num)
    have w694113 : 0 ≤ w648824.v670591 sc 3 := by rw [h3]; positivity
    nlinarith
  have w780940 : d ≤ 4 * a := by
    have : d ^ 2 ≤ (4 * a) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ w579870 (by positivity) two_ne_zero).mp this
  have w352995 : dA ≤ 2 * a := by
    have : w648824.v670591 sc 2 ≤ a := by rw [h2, ha]; exact hinv 900 109 (by norm_num)
    linarith
  have w340827 : 6 * a ≤ w648824.v670591 sc 4 := by
    rw [h4, ha, show u ^ 109 = u ^ 100 * u ^ 9 by ring, mul_inv]
    have w055743 : 0 < (u ^ 9)⁻¹ := by positivity
    have hb : 6 * (u ^ 9)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact w911673
    have hc0 : 0 < (u ^ 100)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  linarith

theorem w964145 {sc : w816080} (hT : w648824.w841544 sc) {D N : ℝ} (hD0 : 0 ≤ D)
    (hN : N ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + D)
    (hD : D ^ 2 ≤ (2 * w648824.v670591 sc 4 + w648824.v670591 sc 2) * N + w648824.v670591 sc 3) :
    D ≤ w648824.v670591 sc 5 := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w404670
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  set u : ℝ := sc.T ^ (1 / 486000 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow w857782 (by norm_num)
  have hu0 : 0 < u := by linarith
  have w462571 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 486000) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]
    congr 1
    ring
  have h2 : w648824.v670591 sc 2 = (u ^ 54000)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold w648824.v670591
    norm_num
  have h3 : w648824.v670591 sc 3 = (u ^ 18000)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold w648824.v670591
    norm_num
  have h4 : w648824.v670591 sc 4 = (u ^ 6000)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold w648824.v670591
    norm_num
  have h5 : w648824.v670591 sc 5 = (u ^ 2000)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold w648824.v670591
    norm_num
  have w912962 : sc.T ^ (1 / 2000 : ℝ) = u ^ 243 := by
    rw [← w462571]
    norm_num
  have w000959 : sc.T = u ^ 486000 := by
    rw [← w462571]
    norm_num
  have w619322 : (62 : ℝ) ≤ u ^ 1757 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 1757) ^ 277 ≤ 62 ^ 277 := pow_le_pow_left₀ (by positivity) hlt.le 277
    have e2 : u ^ 486000 ≤ (u ^ 1757) ^ 277 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have w694113 : (62 : ℝ) ^ 277 < 10 ^ 5000 :=
      calc (62 : ℝ) ^ 277 < 100 ^ 277 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
        _ = 10 ^ 554 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have w414016 : sc.T < sc.T :=
      calc sc.T = u ^ 486000 := w000959
        _ ≤ (u ^ 1757) ^ 277 := e2
        _ ≤ 62 ^ 277 := e1
        _ < 10 ^ 5000 := w694113
        _ ≤ sc.T := w404670
    exact lt_irrefl _ w414016
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  set e : ℝ := (u ^ 2000)⁻¹ with he
  set f : ℝ := (u ^ 5757)⁻¹ with hf
  have he0 : 0 < e := by positivity
  have w029106 : 0 < f := by positivity
  have hef : e ^ 2 = u ^ 1757 * f := by
    rw [he, hf, inv_pow, ← pow_mul]
    field_simp
  have w267770 : 62 * f ≤ e ^ 2 := by rw [hef]; nlinarith
  have w350689 : 2 * w648824.v670591 sc 4 + w648824.v670591 sc 2 ≤ 3 * (u ^ 6000)⁻¹ := by
    rw [h4, h2]
    linarith [hinv 54000 6000 (by norm_num)]
  have w766221 : 6 * (u ^ 6000)⁻¹ ≤ e := by
    rw [he, show u ^ 6000 = u ^ 2000 * u ^ 4000 by ring, mul_inv]
    have w574991 : (6 : ℝ) ≤ u ^ 4000 := le_trans (by norm_num) (le_trans w619322 (pow_le_pow_right₀ hu1 (by norm_num)))
    have hb : 6 * (u ^ 4000)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact w574991
    have hc0 : 0 < (u ^ 2000)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  have w008711 : (u ^ 6000)⁻¹ * u ^ 243 = f := by
    rw [hf, show u ^ 6000 = u ^ 5757 * u ^ 243 by ring, mul_inv]
    field_simp
  have h3f : w648824.v670591 sc 3 ≤ f := by rw [h3, hf]; exact hinv 18000 5757 (by norm_num)
  have ha0 : 0 ≤ 2 * w648824.v670591 sc 4 + w648824.v670591 sc 2 := by
    rw [h4, h2]; positivity
  have w570796 : 0 ≤ u ^ 243 := by positivity
  by_contra hlt
  push_neg at hlt
  have hN' : (2 * w648824.v670591 sc 4 + w648824.v670591 sc 2) * N ≤ e / 2 * D + 30 * f := by
    have w456038 : (2 * w648824.v670591 sc 4 + w648824.v670591 sc 2) * N ≤
        (2 * w648824.v670591 sc 4 + w648824.v670591 sc 2) * (10 * u ^ 243) + (2 * w648824.v670591 sc 4 + w648824.v670591 sc 2) * D := by
      rw [← w912962, ← mul_add]
      exact mul_le_mul_of_nonneg_left hN ha0
    have w475049 : (2 * w648824.v670591 sc 4 + w648824.v670591 sc 2) * (10 * u ^ 243) ≤ 30 * f := by
      rw [← w008711]
      nlinarith [mul_le_mul_of_nonneg_right w350689 w570796]
    have w303567 : (2 * w648824.v670591 sc 4 + w648824.v670591 sc 2) * D ≤ e / 2 * D := by
      apply mul_le_mul_of_nonneg_right _ hD0
      linarith
    linarith
  have key : D * (D - e / 2) ≤ 31 * f := by nlinarith
  have low : e * (e / 2) < D * (D - e / 2) := by
    have : e / 2 < D - e / 2 := by linarith
    calc e * (e / 2) < D * (e / 2) := by nlinarith
      _ ≤ D * (D - e / 2) := by nlinarith
  nlinarith

theorem w148671 {w : w883580.w178017} {Γ : Type} (X : w131897 → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    w831599 X (K • z) = K • w831599 X z := by
  have hc := w140289 (X := w.A.M.F) X
  have hp := w304560 hc.1 hc.2 z
  refine w894829.w340780 hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [w126598, w126598]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [w889675, w335579, show w831599 X z = v767560.proj {y | v050344 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem w493343 {w : w883580.w178017} (c : ℝ≥0) (A B L v : w.A.M.F) (e : ℝ)
    (h : w530770 (A ⊞₂ B) v ≤ w530770 L v + e * w225675 v) : w530770 (c • A ⊞₂ c • B) v ≤ w530770 (c • L) v + (c : ℝ) * e * w225675 v := by
  rw [← w903466.w658576, w903466.w126598, w903466.w126598]
  have := mul_le_mul_of_nonneg_left h c.2
  calc (c : ℝ) * w530770 (A ⊞₂ B) v ≤ (c : ℝ) * (w530770 L v + e * w225675 v) := this
    _ = (c : ℝ) * w530770 L v + (c : ℝ) * e * w225675 v := by ring

theorem w041741 {w : w883580.w178017} (c : ℝ≥0) (Q L : w.A.M.F) (d : ℝ)
    (h : w225675 L ^ 2 - d ≤ w530770 Q L) : w225675 (c • L) ^ 2 - (c : ℝ) ^ 2 * d ≤ w530770 (c • Q) (c • L) := by
  rw [w903466.w889675, w903466.w335579]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (c : ℝ))
  calc ((c : ℝ) * w225675 L) ^ 2 - (c : ℝ) ^ 2 * d = (c : ℝ) ^ 2 * (w225675 L ^ 2 - d) := by ring
    _ ≤ (c : ℝ) ^ 2 * w530770 Q L := this
    _ = (c : ℝ) * (c : ℝ) * w530770 Q L := by ring

end w920300.v193216.w206120

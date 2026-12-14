module
public import P.M87003
public import P.M05145
public import P.M23987
public import P.M93060
public import P.M56492
public import P.M94734

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w165149

open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w019428 {a s ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hs : a - ε ≤ s) :
    a ^ 2 - 3 * ε * a - ε ^ 2 / 4 ≤ s ^ 2 - ε * s := by
  by_cases h : a ≤ 3 * ε
  · nlinarith [sq_nonneg (s - ε / 2)]
  · push_neg at h
    have h1 : 0 ≤ s - ε / 2 - (a - 3 * ε / 2) := by linarith
    have h2 : 0 ≤ s - ε / 2 + (a - 3 * ε / 2) := by linarith
    nlinarith [mul_nonneg h1 h2]


theorem w173734 (T : ℝ) (n : ℕ) : T ^ (-(n : ℤ)) = T⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem w319543 {t a F K A e O T β : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hT : 100 ≤ T) (hβ : 0 < β)
    (hA : β ≤ A) (hK : T ^ 60 ≤ K) (he : e = β / T ^ 9 + β / T ^ 100) (hO : O = β ^ 2 * T ^ 40)
    (hFa : A * a - e ≤ F / K) :
    t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) ≤ t * (F ^ 2 / K - O - e * F) / (K * A ^ 2) := by
  have w735590 : 0 < T := by linarith
  have w921895 : 0 < A := hβ.trans_le hA
  have w541066 : 0 < K := (pow_pos w735590 60).trans_le hK
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 w735590
  have hy1 : y ≤ 1 / 100 := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hT
  have w462571 : ∀ n : ℕ, T ^ n = (y ^ n)⁻¹ := fun n => by rw [hy, inv_pow, inv_inv]
  set s := F / (K * A) with w333378
  set ε := e / A with w657258
  have hε0 : 0 ≤ ε := by rw [w657258, he]; positivity
  have hs : a - ε ≤ s := by
    have : (A * a - e) / A ≤ F / K / A := div_le_div_of_nonneg_right hFa w921895.le
    rw [sub_div, mul_div_cancel_left₀ _ w921895.ne', div_div] at this
    exact this
  have w354342 : (F ^ 2 / K - O - e * F) / (K * A ^ 2) = s ^ 2 - ε * s - O / (K * A ^ 2) := by
    rw [w333378, w657258]; field_simp; ring
  have hq := w019428 ha hε0 hs
  have w203463 : β / A ≤ 1 := (div_le_one w921895).2 hA
  have hε : ε ≤ 2 * y ^ 9 := by
    have w715732 : y ^ 100 ≤ y ^ 9 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
    have : ε = β / A * (y ^ 9 + y ^ 100) := by
      rw [w657258, he, w462571 9, w462571 100]; field_simp
    rw [this]
    calc β / A * (y ^ 9 + y ^ 100) ≤ 1 * (y ^ 9 + y ^ 9) := by gcongr
      _ = 2 * y ^ 9 := by ring
  have w494166 : O / (K * A ^ 2) ≤ y ^ 20 := by
    rw [hO, div_le_iff₀ (by positivity)]
    have h1 : β ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hβ.le hA 2
    have h3 : T ^ 40 = y ^ 20 * T ^ 60 := by
      rw [hy]; field_simp
    calc β ^ 2 * T ^ 40 = y ^ 20 * (β ^ 2 * T ^ 60) := by rw [h3]; ring
      _ ≤ y ^ 20 * (A ^ 2 * K) := by gcongr
      _ = y ^ 20 * (K * A ^ 2) := by ring
  have hfin : 3 * ε * a + ε ^ 2 / 4 + O / (K * A ^ 2) ≤ (a + 1) * T ^ (-8 : ℤ) := by
    have w376869 : T ^ (-8 : ℤ) = y ^ 8 := by rw [hy]; exact_mod_cast w173734 T 8
    rw [w376869]
    have w634868 : 0 < y ^ 8 := pow_pos hy0 8
    have e1 : 3 * ε * a ≤ 6 * y ^ 9 * a := mul_le_mul_of_nonneg_right (by linarith) ha
    have e2 : 6 * y ^ 9 ≤ y ^ 8 := by
      calc 6 * y ^ 9 = y ^ 8 * (6 * y) := by ring
        _ ≤ y ^ 8 * 1 := mul_le_mul_of_nonneg_left (by linarith) w634868.le
        _ = y ^ 8 := mul_one _
    have w694113 : ε ^ 2 / 4 ≤ y ^ 18 := by
      have : ε ^ 2 ≤ (2 * y ^ 9) ^ 2 := pow_le_pow_left₀ hε0 hε 2
      have h4 : (2 * y ^ 9) ^ 2 = 4 * y ^ 18 := by ring
      linarith
    have w033666 : y ^ 18 ≤ y ^ 8 / 2 := by
      have : y ^ 18 = y ^ 8 * y ^ 10 := by ring
      have w754179 : y ^ 10 ≤ 1 / 2 := by
        calc y ^ 10 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left w754179 w634868.le
      linarith
    have w574061 : y ^ 20 ≤ y ^ 8 / 2 := by
      have : y ^ 20 = y ^ 8 * y ^ 12 := by ring
      have h12 : y ^ 12 ≤ 1 / 2 := by
        calc y ^ 12 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h12 w634868.le
      linarith
    have w727708 : 6 * y ^ 9 * a ≤ y ^ 8 * a := mul_le_mul_of_nonneg_right e2 ha
    linarith
  rw [mul_div_assoc, w354342]
  have : a ^ 2 - (a + 1) * T ^ (-8 : ℤ) ≤ s ^ 2 - ε * s - O / (K * A ^ 2) := by linarith
  calc t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) = t * (a ^ 2 - (a + 1) * T ^ (-8 : ℤ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this ht

namespace v999155

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : v999155 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w354613 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem w260440 : 2 ≤ D.cur.k := by
  have hT := sc.w487912
  have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
    calc (2 : ℝ) ≤ 100 := by norm_num
      _ ≤ sc.T := hT
      _ = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact_mod_cast h1.trans D.w354613

theorem w565634 (u : 𝓞 L) (v : C) (huv : p.1.ι (D.w696289.τ • u) = p.1.ι (D.w696289.τ • D.ul v)) :
    (w025540 (D.w696289.τ • u)).map p.1.ι = w004295 (D.v749107 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w025540, w004295, v999155.v749107, huv]

theorem w432161 (u : 𝓞 L) :
    w110438 (toF (𝔽 := L) (w025540 (D.w696289.τ • u))) = ((((D.w696289.τ • u : 𝓞 L)) : L), 1) := by
  simp [w110438, toF, w025540]

theorem w731602 (u : 𝓞 L) (hu : ∀ v', D.w696289.τ • u ≠ (D.cur.cN v' : 𝓞 L)) :
    D.cur.D.w932892 (w110438 (toF (𝔽 := L) (w025540 (D.w696289.τ • u)))) := by
  rw [D.w432161 u]
  refine ⟨by simp, fun v' => ?_⟩
  simp only [w904492.v999155.v957874, D.cur.hg v', toF, w025540]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, map_one, map_neg, mul_one, one_mul]
  intro h
  apply hu v'
  apply NumberField.RingOfIntegers.ext
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)


theorem w712841 (u : 𝓞 L) (hu : ∀ v', D.w696289.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : w131897 → 𝓞 L) (w846249 : Loc V₀)
    (hpr : v780494 (fun o => V₀ o ≠ D.w696289.V none o + u * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x) :
    dist ((w.res p).w420401 (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.v565840.v892529 (w110438 (toF (𝔽 := L) (w025540 (D.w696289.τ • u))))))
      (D.w696289.w056814.toNNReal • w.w420401 p x) ≤ g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
  rw [D.w432161 u]
  have w423081 := D.cur.w414014 u hu hh V₀ w846249 hpr x hx
  have w850081 := D.cur.mean ((((D.w696289.τ • u : 𝓞 L)) : L), 1) (by simp)
  have w306636 : (0 : ℝ) < D.cur.k := by have := D.w260440; positivity
  have w418967 : D.w696289.w056814.toNNReal • w.w420401 p x = (w.res p).w420401 (D.w696289.w056814.toNNReal • x) :=
    ((w.res p).w817772 _ _).symm
  rw [w418967]
  refine ((w.res p).w429674 _ _).trans ?_
  set f := D.cur.D.v565840.v892529 ((((D.w696289.τ • u : 𝓞 L)) : L), 1)
  have hc : dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.w219048) ≤ g.β / sc.T ^ 100 := by
    rw [w903466.v039638, dist_comm, v155653.w979750, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ w306636]
    rw [mul_div_assoc] at w850081
    exact w850081
  calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.w219048) +
        dist (((D.cur.k : ℝ≥0))⁻¹ • f.w219048) (D.w696289.w056814.toNNReal • x) := dist_triangle _ _ _
    _ ≤ g.β / sc.T ^ 100 + g.β / sc.T ^ 9 := add_le_add hc w423081
    _ = _ := add_comm _ _

theorem w211133 (v : C) {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 ≤ 2 * (w.res p).v166931 D.cur.D.v565840 (D.v749107 v) (2 * (D.w696289.R₀ + 3)) / D.cur.k) : d ≤ g.β / sc.T ^ 9 := by
  have hT := sc.w487912
  have w735590 : 0 < sc.T := by linarith
  have w306636 : (0 : ℝ) < D.cur.k := by have := D.w260440; positivity
  have hOr := D.ord v (2 * (D.w696289.R₀ + 3))
  have hβ := g.w751549
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine h.trans ?_
  rw [div_pow, div_le_div_iff₀ w306636 (by positivity)]
  have hk := D.w354613
  have w849395 : 2 * sc.T ^ 58 ≤ sc.T ^ 60 := by
    have : sc.T ^ 60 = sc.T ^ 58 * sc.T ^ 2 := by ring
    rw [this]
    have : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    nlinarith [pow_pos w735590 58]
  have hO : (w.res p).v166931 D.cur.D.v565840 (D.v749107 v) (2 * (D.w696289.R₀ + 3)) ≤ g.β ^ 2 * sc.T ^ 40 := hOr
  calc 2 * (w.res p).v166931 D.cur.D.v565840 (D.v749107 v) (2 * (D.w696289.R₀ + 3)) * (sc.T ^ 9) ^ 2
      ≤ 2 * (g.β ^ 2 * sc.T ^ 40) * (sc.T ^ 9) ^ 2 := by gcongr
    _ = g.β ^ 2 * (2 * sc.T ^ 58) := by ring
    _ ≤ g.β ^ 2 * sc.T ^ 60 := by gcongr
    _ ≤ g.β ^ 2 * D.cur.k := by gcongr

theorem w413964 (u : 𝓞 L) (hu : ∀ v', D.w696289.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.w696289.τ • u) = p.1.ι (D.w696289.τ • D.ul v)) (V₀ : w131897 → 𝓞 L) (w846249 : Loc V₀)
    (hpr : v780494 (fun o => V₀ o ≠ D.w696289.V none o + u * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x) :
    dist (D.v932159.v892529 (D.v749107 v)) (w.w420401 p x) ≤ D.w165681 := by
  have hT := sc.w487912
  have w735590 : 0 < sc.T := by linarith
  have hβ := g.w751549
  have w106705 : 0 < D.w696289.w056814 := hβ.trans_le D.w696289.w163821
  have hg : (w025540 (D.w696289.τ • u)).det = 1 := by simp [w025540, Matrix.det_fin_two]
  have hsq := (w.res p).w127729 D.cur.D D.w260440 (fun v' => (D.cur.hR v').le) hg
    (D.w565634 u v huv) (D.w731602 u hu) (le_refl (2 * (D.w696289.R₀ + 3)))
  have w110546 := D.w211133 v dist_nonneg hsq
  have w469865 := D.w712841 u hu hh V₀ w846249 hpr x hx
  have w167635 : w904492.v749107 (D.v749107 v) = w110438 (w004295 (D.v749107 v)) := by simp [v999155.v749107, w904492.v749107, w110438, w004295]
  set A₀ : ℝ≥0 := D.w696289.w056814.toNNReal
  have hA₀ : (A₀ : ℝ) = D.w696289.w056814 := Real.coe_toNNReal _ w106705.le
  have w115959 : A₀ ≠ 0 := by
    intro h; have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h; simp only [hA₀, NNReal.coe_zero] at this; linarith
  set w358701 := (w.res p).w520393 D.cur.D.v565840 (w110438 (w004295 (D.v749107 v)))
  set Af := (w.res p).w420401 (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.v565840.v892529 (w110438 (toF (𝔽 := L) (w025540 (D.w696289.τ • u)))))
  have e1 : D.v932159.v892529 (D.v749107 v) = A₀⁻¹ • (((D.cur.k : ℝ≥0))⁻¹ • w358701) := by
    rw [v999155.v932159, w507421.w794391, w167635, smul_smul, mul_inv, mul_comm]
  have e2 : w.w420401 p x = A₀⁻¹ • (A₀ • w.w420401 p x) := by
    rw [smul_smul, inv_mul_cancel₀ w115959, one_smul]
  rw [e1, e2, w903466.v039638, NNReal.coe_inv, hA₀]
  have w631905 : dist (((D.cur.k : ℝ≥0))⁻¹ • w358701) (A₀ • w.w420401 p x) ≤
      g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) := by
    calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • w358701) Af + dist Af (A₀ • w.w420401 p x) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm] at w110546; linarith
  have w203463 : g.β / D.w696289.w056814 ≤ 1 := (div_le_one w106705).2 D.w696289.w163821
  have w715732 : 1 / sc.T ^ 100 ≤ 1 / sc.T ^ 9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have w004267 : (0 : ℝ) ≤ 1 / sc.T ^ 9 := by positivity
  calc D.w696289.w056814⁻¹ * dist (((D.cur.k : ℝ≥0))⁻¹ • w358701) (A₀ • w.w420401 p x)
      ≤ D.w696289.w056814⁻¹ * (g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100)) :=
        mul_le_mul_of_nonneg_left w631905 (inv_nonneg.2 w106705.le)
    _ = g.β / D.w696289.w056814 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 100) := by field_simp; ring
    _ ≤ 1 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 9) := by gcongr
    _ ≤ D.w165681 := by
      rw [v999155.w165681, show (-9 : ℤ) = -((9 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      linarith

theorem w573146 (u : 𝓞 L) (hu : ∀ v', D.w696289.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.w696289.τ • u) = p.1.ι (D.w696289.τ • D.ul v)) (V₀ : w131897 → 𝓞 L) (w846249 : Loc V₀)
    (hpr : v780494 (fun o => V₀ o ≠ D.w696289.V none o + u * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.w696289.w056814) :
    t * w225675 (w.w420401 p x) ^ 2 - t * (w225675 (w.w420401 p x) + 1) * sc.T ^ (-8 : ℤ) ≤ w628217.v748064 (D.v749107 v) (t • w.w420401 p x) D.v932159 := by
  have hT := sc.w487912
  have hβ := g.w751549
  have w106705 : 0 < D.w696289.w056814 := hβ.trans_le D.w696289.w163821
  have hg : (w025540 (D.w696289.τ • u)).det = 1 := by simp [w025540, Matrix.det_fin_two]
  have hA₀ : ((D.w696289.w056814.toNNReal : ℝ≥0) : ℝ) = D.w696289.w056814 := Real.coe_toNNReal _ w106705.le
  have ht' : t ≤ D.w696289.w056814.toNNReal := by
    rw [← NNReal.coe_le_coe, hA₀]; exact ht
  have w306636 : (0 : ℝ) < D.cur.k := by have := D.w260440; positivity
  have he := D.w712841 u hu hh V₀ w846249 hpr x hx
  have hcon := (w.res p).w091330 D.cur.D D.w260440 (fun v' => (D.cur.hR v').le) D.w696289.w056814.toNNReal hg
    (D.w565634 u v huv) (D.w731602 u hu) (le_refl (2 * (D.w696289.R₀ + 3)))
    (D.ord v (2 * (D.w696289.R₀ + 3))) he ht'
  refine le_trans ?_ hcon
  set f := D.cur.D.v565840.v892529 (w110438 (toF (𝔽 := L) (w025540 (D.w696289.τ • u))))
  have w029106 : w110438 (toF (𝔽 := L) (w025540 (D.w696289.τ • u))) ≠ 0 := by
    rw [D.w432161 u]; simp
  have w441161 : w225675 ((w.res p).w637387 D.cur.D.v565840) = w225675 f := (w.res p).w596685 D.cur.D.v565840 w029106
  rw [w441161, hA₀]
  have hFa : D.w696289.w056814 * w225675 (w.w420401 p x) - (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) ≤ w225675 f / D.cur.k := by
    have h1 := v155653.w572884 (D.w696289.w056814.toNNReal • w.w420401 p x)
      ((w.res p).w420401 (((D.cur.k : ℝ≥0))⁻¹ • f))
    rw [w903466.w889675, hA₀, ((w.res p).w194888 _).2, w903466.w889675, NNReal.coe_inv, NNReal.coe_natCast,
      dist_comm] at h1
    have h2 : (D.cur.k : ℝ)⁻¹ * w225675 f = w225675 f / D.cur.k := by rw [inv_mul_eq_div]
    linarith
  exact w319543 t.2 (w903466.w603083 _) hT hβ D.w696289.w163821 D.w354613 rfl rfl hFa

end v999155

end w883580.Field.v690086.w993584.w165149

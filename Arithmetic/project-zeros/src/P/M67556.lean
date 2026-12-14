module
public import P.M23050
public import P.M67785
public import P.M60352
public import P.M01917
public import P.M54249
public import P.M26940
public import P.M30703
public import P.M92004
public import P.M96460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

namespace w646821

theorem w681584 {T x : ℝ} (hT : 1 ≤ T)
    (w654594 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have w404670 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := w654594

theorem w096098 {T : ℝ} (hT : 4 ≤ T)
    (w654594 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (w679150 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w400209 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have w957931 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ w857782
  have w460386 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le w400209 w957931
  have w880555 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log w190203).symm
      _ ≤ _ := Real.exp_le_exp.mpr w679150
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, w109546, w328297⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, w900818, w941211⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul w460386 w957931 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right w109546 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have w089491 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) w957931).trans w328297
  have w038899 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) w957931
  have w307765 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) w089491
  have w206190 : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ w857782 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have w884515 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left w206190 hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast w307765, by exact_mod_cast (lt_of_lt_of_le w307765 (w038899.trans w900818)), ?_, w900818,
    w681584 w857782 w654594 w089491 w884515, w681584 w857782 w654594 (w089491.trans (w038899.trans w900818)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right w880555 (by positivity)).trans w328297


theorem w478279 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) :
    w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem w990075 {w779923 : w566519} {a : ℕ → ℝ → ℝ≥0} (ha : w779923.w616240 a) (t : ℝ≥0) :
    w779923.w616240 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

variable {w : w883580.w178017} {sc : w816080} {q q' : ℕ} [NeZero q] [NeZero q']

theorem w719363 : v527728 (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  have e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, h⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]
        rw [← h]; ring
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem w171186 (hT : w648824.w841544 sc) {Q : ℕ} [NeZero Q] (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hq' : (q' : ℝ) * sc.T ^ 4 ≤ q) {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc Q a)
    {y : w889322 w (ZMod q × ZMod q')} {δ : ℝ}
    (h : Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') =>
      B + (((d.1 - ((d.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + ((d.2.val : ℕ) : ZMod Q)) J.tow223076.tow889322 y δ) :
    Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') => B + ((d.1.val : ℕ) : ZMod Q)) J.tow223076.tow889322 y
      (δ + 2 * w648824.v670591 sc 1) := by
  refine ⟨fun d => (Equiv.addRight _).bijective, fun A X w611673 => ?_⟩
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hE : w369767 (v908891 A fun o => e (X o)) :=
    w723595 (v477383.w546029 ((Equiv.refl (ZMod Q)).prodCongr e)) _ w611673
  obtain ⟨hA, w669738, hIE⟩ := w250976.1 hE
  obtain ⟨hX1, hβ, hI1⟩ := w250976.1 (show w369767 (v908891 (fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (fun o => (X o).2)) from w669738)
  have hκ : ∀ x : ZMod q', |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro x
    have hx : (x.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt x).le
    have w216720 : (0 : ℝ) ≤ sc.T ^ 4 := by positivity
    calc |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 = (x.val : ℝ) * sc.T ^ 4 := by
          rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      _ ≤ q' * sc.T ^ 4 := mul_le_mul_of_nonneg_right hx w216720
      _ ≤ q := hq'
  have hw := w648824.w540824.w693119 hT w869645 hq J (A := A) (X := fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (β := fun o => (X o).2) hA hX1 hβ.1 (show Indep A (v908891 _ _) from hIE) hI1 (fun x : ZMod q' => ((x.val : ℕ) : ℤ)) hκ
  have h1 := h.2 A X w611673
  calc dist (J.tow223076.tow889322.Y A ⊞₂ y.Y X)
        (J.tow223076.tow889322.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
      ≤ dist (J.tow223076.tow889322.Y A ⊞₂ y.Y X) (J.tow223076.tow889322.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
        + dist (J.tow223076.tow889322.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
          (J.tow223076.tow889322.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ δ + 2 * w648824.v670591 sc 1 := by
        refine add_le_add h1 ((w612804 _ _ _).trans ?_)
        have hw' := hw
        simp only [Int.cast_natCast, sub_add_cancel] at hw'
        exact hw'


theorem w576569 {sc : w816080} (hT : w648824.w841544 sc) :
    w648824.v670591 sc 1 + 10 * (w648824.v670591 sc 1 + w648824.v670591 sc 1 + 2 * w648824.v670591 sc 1) * sc.T ^ (1 / 1000 : ℝ) ≤ w648824.v670591 sc 2 ∧
    ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) → x ≤ sc.T ^ (1 / 2 : ℝ) / 2 := by
  have w429335 : (2 : ℝ) ^ 9000 ≤ (10 : ℝ) ^ 5000 := by
    calc (2 : ℝ) ^ 9000 = 8 ^ 3000 := by rw [show (9000 : ℕ) = 3 * 3000 from rfl, pow_mul]; norm_num
      _ ≤ 10 ^ 3000 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set r := sc.T ^ (1 / 9000 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos w404670 _
  have w351038 : ∀ x : ℝ, sc.T ^ x = r ^ (9000 * x) := fun x => by
    rw [hr, ← Real.rpow_mul w404670.le]; ring_nf
  have w367731 : (2 : ℝ) ≤ r := by
    have h : ((2 : ℝ) ^ (9000 : ℕ) : ℝ) ≤ sc.T := w429335.trans hT.1
    calc (2 : ℝ) = ((2 : ℝ) ^ (9000 : ℕ)) ^ (1 / 9000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ r := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have e1 : w648824.v670591 sc 1 = r ^ (-3000 : ℝ) := by unfold w648824.v670591; rw [w351038]; norm_num
  have e2 : w648824.v670591 sc 2 = r ^ (-1000 : ℝ) := by unfold w648824.v670591; rw [w351038]; norm_num
  have w694113 : sc.T ^ (1 / 1000 : ℝ) = r ^ (9 : ℕ) := by rw [w351038, ← Real.rpow_natCast]; norm_num
  have w033666 : sc.T ^ (1 / 2 : ℝ) = r ^ (4500 : ℕ) := by rw [w351038, ← Real.rpow_natCast]; norm_num
  have w911673 : (64 : ℝ) ≤ r ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) w367731 6; norm_num at this; linarith
  have w004267 : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ hr1
  refine ⟨?_, fun x hx0 hx => ?_⟩
  · have key : 1 + 40 * r ^ 9 ≤ r ^ (2000 : ℝ) := by
      rw [show (2000 : ℝ) = ((2000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc 1 + 40 * r ^ 9 ≤ 64 * r ^ 9 := by linarith
        _ ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right w911673 (by positivity)
        _ = r ^ 15 := by ring
        _ ≤ r ^ 2000 := pow_le_pow_right₀ hr1 (by norm_num)
    rw [e1, e2, w694113]
    calc r ^ (-3000 : ℝ) + 10 * (r ^ (-3000 : ℝ) + r ^ (-3000 : ℝ) + 2 * r ^ (-3000 : ℝ)) * r ^ 9
        = r ^ (-3000 : ℝ) * (1 + 40 * r ^ 9) := by ring
      _ ≤ r ^ (-3000 : ℝ) * r ^ (2000 : ℝ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = r ^ (-1000 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
  · rw [w694113] at hx
    rw [w033666]
    have w619423 : 2 * r ^ 9 ≤ (r ^ 4500 / 2) ^ 2 := by
      have h1 : r ^ 15 ≤ r ^ 9000 := pow_le_pow_right₀ hr1 (by norm_num)
      have h2 : 8 * r ^ 9 ≤ r ^ 15 := by
        calc 8 * r ^ 9 ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = r ^ 15 := by ring
      calc 2 * r ^ 9 ≤ r ^ 9000 / 4 := by linarith
        _ = (r ^ 4500 / 2) ^ 2 := by ring
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_left₀ hc (by positivity) (two_ne_zero)
    linarith

end w646821

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem w723582 (H : v232698 w sc w779923 q q' p g g' top lam)
    {w289867 : w551197 w sc q ((1 - lam) • g')} {w046715 : w551197 w sc q' ((1 - lam) • g)} (w119817 : w648824.w464626 w289867)
    (w417601 : w648824.w464626 w046715) {d : ℕ → ℝ → ℝ≥0} (hd : w883580.w849085 sc.n d) (hdt : w779923.w616240 d)
    (w620500 : ∀ j μ, d j μ ≤ top j μ) {w002325 : w551197 w sc q d} (w052822 : w648824.w464626 w002325)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    w883580.w081091 sc.n ((1 - lam) • g) d - w648824.v670591 sc 2 ≤
      w530770 (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X') (w002325.Y Z) := by
  classical
  have w749152 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w216720 : (4 : ℝ) ≤ sc.T := by linarith
  have w480655 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, w307765, w201064, w071167, w829011, ⟨w328297, w109546⟩, ⟨w900818, w941211⟩⟩ :=
    w646821.w096098 w216720 H.w654594 w480655 H.w147868
  haveI : NeZero Q := ⟨w307765.ne'⟩
  haveI : NeZero Q₂ := ⟨w201064.ne'⟩
  obtain ⟨-, sg, w432980, -⟩ := H.w321324
  obtain ⟨-, tg, tg', -⟩ := H.tiles
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hgg : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.w131021 j μ) (by positivity)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hgg j μ).trans (hg' j μ)
  have w753068 := H.w746093 _ (w646821.w478279 w432980 (1 - lam)) (w646821.w990075 tg' (1 - lam)) hg'
  have w508236 := H.w746093 _ (w646821.w478279 sg (1 - lam)) (w646821.w990075 tg (1 - lam)) hg
  have w224615 := H.w746093 d hd hdt w620500
  have w173335 : w.w514595 sc Q ((1 - lam) • g') := (w753068.1 Q w328297 w109546).some
  have w961230 : w.w514595 sc Q ((1 - lam) • g) := (w508236.1 Q w328297 w109546).some
  have w968165 : w.w514595 sc Q₂ ((1 - lam) • g) := (w508236.1 Q₂ w900818 w941211).some
  have w504786 : w.w514595 sc Q d := (w224615.1 Q w328297 w109546).some
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity)).trans H.qq
  have w772288 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)).trans w071167
  have w826017 : (q' : ℝ) * sc.T ^ 10 ≤ Q := H.qq.trans w772288
  have L1 := w648824.w719659 hgg w961230 w173335 w829011 w941211 w968165 w119817 w071167 w109546 H.w350050
  have L2 := w648824.w719659 (fun _ _ => le_rfl) w961230 w961230 w829011 w941211 w968165 w417601 w826017 w109546 H.w350050
  have w812278 := w854150 L1 (w646821.w719363 (q := q) (q' := q'))
  have w070452 := w854150 L2 (w650351 (Φ := ZMod q) (Γ := ZMod q'))
  set u := v663963 _ (w646821.w719363 (q := q) (q' := q')) w289867.tow889322 with hu
  set v := v663963 _ (w650351 (Φ := ZMod q) (Γ := ZMod q')) w046715.tow889322 with w573381
  have w064955 := v455543 w812278 v
  have M2 := w958393 (v455543 w070452 u) (y' := add u v) (e := 0) (fun X _ => by
    rw [dist_le_zero]; exact w661912 _ _)
  have M := w172352 w064955 M2
  have M' := w646821.w171186 H.w350050 w109546 w071167 hq w961230 (y := add u v) (δ := w648824.v670591 sc 1 + (w648824.v670591 sc 1 + 2 * 0)) M
  obtain ⟨E, hE, -⟩ := w357961.w080701.w264918 (ZMod Q) w437781.1
  have w775035 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have hsq : sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := by nlinarith
  have hga : w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((w648824.w740293.w741716 w961230 hE).trans H.w350050.2.1).trans hsq
  have hgd : w081091 sc.n d d ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((w648824.w740293.w741716 w504786 hE).trans H.w350050.2.1).trans hsq
  obtain ⟨hfin, hnb⟩ := w646821.w576569 H.w350050
  have hy : ∀ X : w131897 → ZMod q × ZMod q', w369767 X → w225675 ((add u v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := w648824.w348364.w858312 H.w350050 w173335 w119817
      (w723595 (w646821.w719363 (q := q) (q' := q')) X hX)
    have h2 := w648824.w348364.w858312 H.w350050 w961230 w417601 (w723595 w650351 X hX)
    have n1 := hnb _ (w603083 _) h1
    have w570428 := hnb _ (w603083 _) h2
    calc w225675 ((add u v).Y X) ≤ w225675 (u.Y X) + w225675 (v.Y X) := w648824.w662499.w342624 _ _
      _ ≤ sc.T ^ (1 / 2 : ℝ) / 2 + sc.T ^ (1 / 2 : ℝ) / 2 := add_le_add n1 w570428
      _ = sc.T ^ (1 / 2 : ℝ) := by ring
  have hip := w648824.w625948 H.w350050 w775035 le_rfl hga hgd (χ := Prod.fst) w668252 w961230 (add u v) hy M' w071167 w109546 w504786
    w052822 w437781
  have w214820 : (add u v).Y (fun o => (Z o, X' o)) = w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X' := rfl
  rw [w214820] at hip
  linarith

end w920300.v193216.w523470.w405892

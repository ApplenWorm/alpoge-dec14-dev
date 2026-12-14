module

public import P.M40442
public import P.M59124
public import P.M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w614766

open w883580 w357961 w357961.w080701 w903466

theorem w367241 {c j : ℕ} {sc : w816080} {g : w566519} {T'' : ℝ} (hW : w386538 c sc g sc.T) (w414016 : sc.T ≤ T'')
    (w462571 : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) : w386538 j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := hW
  have w404670 : 0 < T'' := by linarith [sc.w487912]
  refine ⟨h1.trans w414016, h2.trans w414016, w462571.trans h3, hb.trans h4, hb.trans h5, w911673, fun P hP => ?_, w376869⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) w462571
  gcongr

theorem w114238 (sc : w816080) {β : ℝ} (hβ : 1 ≤ β) {C k cH : ℕ}
    (hC : 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 ≤ C) (hY : (β * sc.T) ^ C ≤ sc.Y) (q : ℕ) [NeZero q]
    (w142431 : Real.log q ≤ sc.T / 4) :
    ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ Q₀ ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ Q₀ ∧ Real.log Q₀ ≤ 2 * sc.T := by
  have hT := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w180309 := w816080.w722368 sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have w146394 : Real.log sc.Y ≤ sc.T := by nlinarith [sc.w746105, w180309.2.1]
  have w331395 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have w155280 : Real.log 4 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w996621 : Real.log (β * sc.T) = Real.log β + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have w605702 : (C : ℝ) * Real.log (β * sc.T) ≤ sc.T := by
    have hpos : 0 < (β * sc.T) ^ C := pow_pos (by nlinarith) C
    have h1 : Real.log ((β * sc.T) ^ C) ≤ Real.log sc.Y := Real.log_le_log hpos hY
    rw [Real.log_pow] at h1
    linarith
  have w740422 : 0 ≤ Real.log (β * sc.T) := by rw [w996621]; linarith
  have w826553 : Real.log (4 * sc.T) ≤ 2 * Real.log (β * sc.T) := by
    rw [Real.log_mul (by norm_num) (by positivity), w996621]; linarith
  have w761602 : Real.log (β * (4 * sc.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (β * sc.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have : Real.log β ≤ Real.log (β * sc.T) := by rw [w996621]; linarith
    nlinarith
  have w821773 : 4 * ((k : ℝ) + 10) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 * (k + 10) ≤ C by omega)) w740422
  have w221389 : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * cH * (2 * k + 3) ≤ C by nlinarith)) w740422
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have w597482 : 0 < sc.Y := by linarith [w180309.1]
  have w053895 : 1 ≤ (q : ℝ) * (4 * sc.T) ^ (k + 10) :=
    one_le_mul_of_one_le_of_one_le w094685 (one_le_pow₀ (by linarith))
  have w855590 : Real.log ((q : ℝ) * (4 * sc.T) ^ (k + 10)) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have e1 : ((k + 10 : ℕ) : ℝ) = (k : ℝ) + 10 := by push_cast; ring
    rw [e1]
    have h1 : ((k : ℝ) + 10) * Real.log (4 * sc.T) ≤ ((k : ℝ) + 10) * (2 * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left w826553 (by positivity)
    linarith
  have w228078 : Real.log (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (β * (4 * sc.T) ^ (k + 1)) ≤
        (cH : ℝ) * ((2 * k + 3) * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left w761602 (Nat.cast_nonneg _)
    have h3 := sc.w746105
    linarith
  obtain ⟨M, hM1, hM2, w891657, w260099⟩ : ∃ M : ℝ, (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ M ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ M ∧ 1 ≤ M ∧ Real.log M ≤ 3 * sc.T / 2 := by
    rcases le_total ((q : ℝ) * (4 * sc.T) ^ (k + 10)) (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) with h | h
    · exact ⟨_, h, le_rfl, w053895.trans h, w228078⟩
    · exact ⟨_, le_rfl, h, w053895, w855590⟩
  have w359129 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  have w078687 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have w907752 : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  refine ⟨⌈M⌉₊, ⟨w359129.ne'⟩, hM1.trans w078687, hM2.trans w078687, ?_⟩
  have h1 := Real.log_le_log (by positivity) w907752
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have := Real.log_two_lt_d9
  linarith

set_option maxHeartbeats 800000 in
theorem w635191 (hS : w416668) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      w192698 c sc g q₀ l L m a q →
      ∃ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
        w192698 k (w197611 sc k hG he) g q₀ l L m a q ∧ (4 * sc.T) ^ 10 ≤ sc.G ∧
        ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (w197611 sc k hG he).T ^ 10 ≤ Q₀ ∧
          (q : ℝ) * (w197611 sc k hG he).T ^ k ≤ Q₀ ∧
          Real.log Q₀ ≤ (w197611 sc k hG he).T / 2 ∧ Nonempty (w.w514595 (w197611 sc k hG he) Q₀ a) := by
  obtain ⟨cH, hH⟩ := w334618 hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro w sc g q₀ l L m a q _ w181343
  obtain ⟨⟨⟨he, w665466⟩, hW⟩, hG, hq₀, w474728, w717807, hL, hm, hst, hle, hon, w054873, hq, w142431⟩ := w181343
  have hT := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have w231552 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have w841855 : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have w236722 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ w857782 hj
  have w829595 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ w813904 hj
  have w203463 : ∀ i j : ℕ, (g.β * (4 * sc.T) ^ j) ^ i ≤ (g.β * sc.T) ^ ((2 * j + 1) * i) := by
    intro i j
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ j ≤ g.β * sc.T ^ (2 * j) := mul_le_mul_of_nonneg_left (w841855 j) (by linarith)
      _ ≤ g.β ^ (2 * j + 1) * sc.T ^ (2 * j + 1) :=
          mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ w857782 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ (2 * j + 1) := (mul_pow _ _ _).symm
  have w093538 : 8 * sc.T ≤ sc.G := by
    have h1 := w829595 2 (by omega)
    have h2 : sc.T ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) w231552 2
    nlinarith
  have w833019 : (4 * sc.T) ^ 10 ≤ sc.G :=
    ((w841855 10).trans (w236722 _ (by omega))).trans ((pow_le_pow_left₀ (by linarith) w231552 C).trans hG)
  have w272106 : 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T ^ C := by
    calc 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T * sc.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (w841855 _) (by positivity) (by linarith)
      _ = sc.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ _ := w236722 _ (by omega)
  have w908112 : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
    have hpos : 0 < (4 * sc.T) ^ (k + 1) := by positivity
    have w842435 : 0 < sc.T ^ C := by positivity
    calc 4 * sc.e ≤ 4 * (sc.T ^ C)⁻¹ := by linarith
      _ ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ w842435, inv_mul_eq_div, le_div_iff₀ hpos]
        exact w272106
  have hb1 : (g.β * (4 * sc.T)) ^ k ≤ (g.β * sc.T) ^ (3 * k) := by
    have := w203463 k 1
    rw [pow_one] at this
    simpa [show (2 * 1 + 1) * k = 3 * k by ring] using this
  refine ⟨w093538, w908112, ⟨⟨⟨?_, w665466⟩, ?_⟩, ?_, hq₀, ?_, w717807, ?_, hm, hst, hle, hon, w054873, ?_, ?_⟩, w833019, ?_⟩
  · show ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ k)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  · show w386538 k sc g (4 * sc.T)
    exact w367241 hW (by linarith) ((w841855 k).trans (w236722 _ (by omega))) (hb1.trans (w829595 _ (by omega)))
  · show (g.β * (4 * sc.T)) ^ k ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
    refine le_max_of_le_right (w699652 (by positivity) ?_)
    calc ((g.β * (4 * sc.T)) ^ k) ^ 10 ≤ ((g.β * sc.T) ^ (3 * k)) ^ 10 := pow_le_pow_left₀ (by positivity) hb1 10
      _ = (g.β * sc.T) ^ (30 * k) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ C := w829595 _ (by omega)
      _ ≤ sc.G := hG
  · show (q₀ : ℝ) ≤ 4 * sc.T
    linarith
  · show Real.exp (L * g.η) ≤ q₀ * (1 - 1 / (4 * sc.T))
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / (4 * sc.T) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  · show (q₀ : ℝ) ^ m * (4 * sc.T) ^ k ≤ q
    exact (mul_le_mul_of_nonneg_left ((w841855 k).trans (w236722 _ (by omega))) (by positivity)).trans hq
  · show Real.log q ≤ 4 * sc.T / 4
    linarith
  · obtain ⟨Q₀, _, hQa, hQb, w938919⟩ := w114238 sc hβ (C := C) (k := k) (cH := cH) (by omega)
      (hW.2.2.2.1.trans sc.w498222) q w142431
    have hA1 : 1 ≤ 4 * sc.T := by linarith
    refine ⟨Q₀, inferInstance, ?_, ?_, ?_, ?_⟩
    · show (q : ℝ) * (4 * sc.T) ^ 10 ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show (q : ℝ) * (4 * sc.T) ^ k ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show Real.log Q₀ ≤ 4 * sc.T / 2
      linarith
    · have w783926 : 4 * sc.T ≤ (4 * sc.T) ^ (k + 1) := le_self_pow₀ hA1 (by omega)
      have w462571 : ((4 * sc.T) ^ (k + 1)) ^ cH ≤ sc.T ^ C := by
        rw [← pow_mul]; exact (w841855 _).trans (w236722 _ (by nlinarith))
      have hb : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH) := w203463 cH (k + 1)
      have w532205 : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ C := hb.trans (w829595 _ (by nlinarith))
      have hbG : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := by
        refine le_max_of_le_right (w699652 (by positivity) ?_)
        calc ((g.β * (4 * sc.T) ^ (k + 1)) ^ cH) ^ 10 ≤ ((g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH)) ^ 10 :=
              pow_le_pow_left₀ (by positivity) hb 10
          _ = (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH * 10) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ C := w829595 _ (by nlinarith)
          _ ≤ sc.G := hG
      have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one (by linarith)]; linarith)
      have hτ : sc.τ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := by
        have w404670 : 0 < sc.T := by linarith
        have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.w126749.le w857782
        have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
          pow_le_of_le_one (div_nonneg sc.w126749.le w404670.le) (h1.trans he1) (by norm_num)
        have h3 : (sc.T ^ C)⁻¹ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) w462571
        exact sc.w840497.trans (h2.trans (h1.trans (he.trans h3)))
      have w532384 : w849085 sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
      have w354342 : (Q₀ : ℝ) ≤ Real.exp (4 * sc.T) := by
        rw [← Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀) : (0 : ℝ) < Q₀)]
        exact Real.exp_le_exp.2 (by linarith)
      have w643445 : w386538 cH sc g ((4 * sc.T) ^ (k + 1)) :=
        w367241 hW ((by linarith : sc.T ≤ 4 * sc.T).trans w783926) w462571 w532205
      exact hH w (w197611 sc k w093538 w908112) g ((4 * sc.T) ^ (k + 1)) w783926 le_rfl w643445 hbG hτ w665466 a Q₀ w532384 hon hle hQb w354342

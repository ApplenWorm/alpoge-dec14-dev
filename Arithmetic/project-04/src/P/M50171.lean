module

public import P.M62159
import P.M23878

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w181769
open w357961 w357961.w080701

class v080436 where
  m : ℕ
  al : ℕ
  be : ℕ
  t : ℝ
  w713525 : m + 4 ≤ al
  w093699 : 530 ≤ be
def v080436.T [K : v080436] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def v594492 [K : v080436] (_s : Sc) : ℝ := K.t
def v066965 [v080436] (s : Sc) : ℝ := (w439130.w181769.v594492 s)⁻¹ ^ 2
def w485201 [v080436] (s : Sc) (a : ℕ) : ℝ := (w439130.w181769.v594492 s)⁻¹ ^ a
def w687699 [v080436] (s : Sc) (r : ℕ) : ℝ≥0 := ((w439130.w181769.v594492 s) ^ r).toNNReal
def w219224 [v080436] (s : Sc) (κ : ℕ) : ℕ := ⌈(w439130.w181769.v594492 s) ^ κ⌉₊
def v080436.v364617 [K : v080436] (s : Sc) : Prop := v080436.T ≤ (w439130.w181769.v594492 s) ∧ (w439130.w181769.v594492 s) ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J ∧ Real.log s.J ≤ (w439130.w181769.v594492 s)
def v620471 [v080436] : Filter Sc := 𝓟 {s | v080436.v364617 s}
class w488775 [K : v080436] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : v080436]

theorem w412563 {p : Sc → Prop} : (∀ᶠ s in v620471, p s) ↔ ∀ s : Sc, v080436.v364617 s → p s := eventually_principal
theorem w392930 : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem w668024 {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ v080436.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ w392930 (by norm_num)) (by norm_num))
theorem w056155 {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ v080436.T := w668024 (by linarith [w392930 (K := K)])

theorem v836415 {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.w713525 K.w093699

section Sites
variable (x : ℝ) [hx : w488775 x]
theorem w293353 : x ≤ v080436.T := w668024 (by linarith [hx.le, w392930 (K := K)])
theorem w409172 : 2 * x ≤ v080436.T := w668024 (by linarith [hx.le, w392930 (K := K)])
theorem w199443 : 4 * x ≤ v080436.T := w668024 (by linarith [hx.le, w392930 (K := K)])
theorem w359130 : 8 * x ≤ v080436.T := w668024 (by linarith [hx.le, w392930 (K := K)])
theorem w213636 : 6 + 6 * x ≤ v080436.T := w668024 (by linarith [hx.le, w392930 (K := K)])
theorem w339333 : 3 * x + 1 ≤ v080436.T := w668024 (by linarith [hx.le, w392930 (K := K)])
theorem w718734 : 2 * x + 2 ≤ v080436.T := w668024 (by linarith [hx.le, w392930 (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : w488775 (n : ℝ)]
theorem w989761 : (n : ℝ) + 1 ≤ v080436.T := w668024 (by linarith [hn.le, w392930 (K := K)])
theorem w454768 : 1600 * ((n : ℝ) + 1) ≤ v080436.T := w668024 (by linarith [hn.le, w392930 (K := K)])
theorem w519269 : (928 * √(n : ℝ)) ^ 2 ≤ v080436.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact w668024 (by linarith [hn.le, w392930 (K := K)])
theorem w769880 : 2 * √((n : ℝ) + 1) ≤ v080436.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact w668024 (by linarith [hn.le, w392930 (K := K)])
theorem w281415 : 768 * √(n : ℝ) ≤ v080436.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact w668024 (by linarith [hn.le, w392930 (K := K)])
theorem w057071 (x : ℝ) [hx : w488775 x] : 4 * n * x ≤ v080436.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold v080436.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : w488775 (C₀ : ℝ)]
theorem w957347 {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ v080436.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ v080436.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem w218897 {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ v080436.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact w957347 n C₀ (by linarith) (by positivity) (by linarith)
theorem w655402 {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ v080436.T := by
  refine le_trans ?_ (w218897 n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
theorem w671588 : (n : ℝ) * (C₀ + 1) ≤ v080436.T :=
  w957347 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem w874155 : ((n : ℝ) + 4) * C₀ + 21 ≤ v080436.T :=
  (one_mul _).symm.trans_le (w957347 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem w181118 : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ v080436.T :=
  w957347 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem w015482 : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ v080436.T :=
  w957347 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem v080436.v364617.w358736 {s : Sc} (h : v080436.v364617 s) {a : ℕ} (ha : a ≤ K.al) : (w439130.w181769.v594492 s) ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((w056155 (by norm_num)).trans h.1) ha).trans h.2.1
theorem v080436.v364617.w008682 {s : Sc} (h : v080436.v364617 s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.w358736 (Nat.zero_le _)) ha).trans h.2.2.1
theorem w132622 : ∀ᶠ s : Sc in v620471, v080436.v364617 s := w412563.2 fun _ h => h
theorem w659038 : ∀ᶠ s : Sc in v620471, Real.log s.J ≤ (w439130.w181769.v594492 s) := w132622.mono fun _ h => h.2.2.2
theorem w028810 (c : ℝ) (hc : c ≤ v080436.T) : ∀ᶠ s : Sc in v620471, c ≤ (w439130.w181769.v594492 s) := w132622.mono fun _ h => hc.trans h.1
theorem w861565 (c : ℝ) (a : ℕ) (hT : c ≤ v080436.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in v620471, c * (w439130.w181769.v594492 s) ^ a ≤ s.lam := by
  filter_upwards [w028810 c hT, w028810 0 (w439130.w181769.w056155 (by norm_num)), w132622] with s hc h0 h
  calc c * (w439130.w181769.v594492 s) ^ a ≤ (w439130.w181769.v594492 s) * (w439130.w181769.v594492 s) ^ a := by gcongr
    _ = (w439130.w181769.v594492 s) ^ (a + 1) := by ring
    _ ≤ s.lam := h.w358736 ha
theorem w194841 (c : ℝ) (hT : c ≤ v080436.T) : ∀ᶠ s : Sc in v620471, c ≤ s.lam := by simpa using w861565 c 0 hT (w439130.w181769.v836415 (by intro _ _; omega))
theorem w687751 (c : ℝ) (a : ℕ) (hT : c ≤ v080436.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in v620471, c * s.lam ^ a ≤ s.J := by
  filter_upwards [w194841 c hT, w194841 0 (w439130.w181769.w056155 (by norm_num)), w132622] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.w008682 ha
theorem w163605 (c : ℝ) (hT : c ≤ v080436.T) : ∀ᶠ s : Sc in v620471, c ≤ s.J := by simpa using w687751 c 0 hT (w439130.w181769.v836415 (by intro _ _; omega))
theorem w580555 : ∀ᶠ s : Sc in v620471, 2 ≤ (w439130.w181769.v594492 s) ∧ (w439130.w181769.v594492 s) ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [w028810 2 (w439130.w181769.w056155 (by norm_num)), w132622] with s h2 h
  exact ⟨h2, by simpa using h.w358736 (a := 1) (w439130.w181769.v836415 (by intro _ _; omega)), by simpa using h.w008682 (a := 1) (w439130.w181769.v836415 (by intro _ _; omega))⟩
theorem w647544 (n : ℕ) [hn : w488775 (n : ℝ)] : ∀ᶠ s : Sc in v620471, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [w580555, w132622] with s ⟨h2, _, w513829⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.w358736 (w439130.w181769.v836415 (by intro _ _; omega))).trans w513829)
omit K in
private theorem w107971 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem w739528 (c : ℝ) (b a : ℕ) (hT : c ≤ v080436.T) : ∀ᶠ s : Sc in v620471, c * (w439130.w181769.v594492 s) ^ b * (w439130.w181769.w485201 s) (a + b + 1) ≤ (w439130.w181769.w485201 s) a := by
  filter_upwards [w028810 c hT, w028810 1 (w439130.w181769.w056155 (by norm_num))] with s hc h1
  exact w107971 (one_pos.trans_le h1) hc b a
theorem w665127 (c : ℝ) (b a : ℕ) (hT : c ≤ v080436.T) : ∀ᶠ s : Sc in v620471, c * s.lam ^ b * s.w109547 (a + b + 1) ≤ s.w109547 a := by
  filter_upwards [w194841 c hT, w194841 1 (w439130.w181769.w056155 (by norm_num))] with s hc h1
  exact w107971 (one_pos.trans_le h1) hc b a
theorem w639933 (c : ℝ) (a : ℕ) (hT : c ≤ v080436.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in v620471, c * s.w109547 1 ≤ (w439130.w181769.w485201 s) a := by
  filter_upwards [w861565 c a hT ha, w028810 1 (w439130.w181769.w056155 (by norm_num)), w194841 1 (w439130.w181769.w056155 (by norm_num))] with s hc ht hl
  have w630299 : 0 < (w439130.w181769.v594492 s) ^ a := by positivity
  rw [Sc.w109547, w439130.w181769.w485201, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) w630299, one_mul]
  exact hc
theorem w825825 (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in v620471, 1 ≤ (w439130.w181769.w485201 s) a * s.lam := by
  filter_upwards [w861565 1 a (w439130.w181769.w056155 (by norm_num)) ha, w028810 1 (w439130.w181769.w056155 (by norm_num))] with s hc ht
  rw [w439130.w181769.w485201, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem w705811 : ∀ᶠ s : Sc in v620471, (∀ a, 0 < (w439130.w181769.w485201 s) a) ∧ Antitone (w439130.w181769.w485201 s) ∧ (∀ a, 0 < s.w109547 a) ∧ Antitone s.w109547 := by
  filter_upwards [w028810 1 (w439130.w181769.w056155 (by norm_num)), w194841 1 (w439130.w181769.w056155 (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold w439130.w181769.w485201; positivity, fun a b hab => ?_, fun a => by unfold Sc.w109547; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem w537993 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [w488775 (n : ℝ)] : ∀ᶠ s : Sc in v620471, 20 ≤ s.w637976 n C₀ ∧
    s.w637976 n C₀ ≤ ((n + 4) * C₀ + 21) * (w439130.w181769.v594492 s) ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.v929462 n C₀ := by
  filter_upwards [w163605 2 (w439130.w181769.w056155 (by norm_num)), w647544 n, w659038, w163605 3 (w439130.w181769.w056155 (by norm_num))] with s h2 hn w946225 h3
  set N := (n + 4) * C₀ + 20 with hN
  have w513829 : 0 < s.J := by linarith
  have w368594 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have w800715 : s.J ^ N ≤ s.v929462 n C₀ := Nat.le_ceil _
  have w974735 : (s.v929462 n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.v929462 n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ w800715⟩
  · have one : 1 ≤ Real.log s.J := (Real.le_log_iff_exp_le w513829).2 (by linarith [Real.exp_one_lt_d9])
    have w190075 : (20 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20 : ℝ) ≤ (N : ℝ) * Real.log s.J := w190075.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.w637976 n C₀ := Real.log_le_log (by positivity) w800715
  · calc s.w637976 n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) w974735
      _ = ((n + 4) * C₀ + 21) * Real.log s.J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n + 4) * C₀ + 21) * (w439130.w181769.v594492 s) := mul_le_mul_of_nonneg_left w946225 (by positivity)
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem w082124 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, s.J ^ 9 ≤ w716020 C₀ s.J := by
  filter_upwards [w163605 (361 ^ 2) (w439130.w181769.w056155 (by norm_num))] with s w513829
  have h1 : 1 ≤ s.J := le_trans (by norm_num) w513829
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : w816080.w440245 m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨w094685, w423175⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast w094685)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast w423175
    linarith
  have w103511 : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (w816080.w104838 w513829 w103511).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem w759494 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, 0 < w716020 C₀ s.J := by
  filter_upwards [w082124 h, w163605 1 (w439130.w181769.w056155 (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end w439130.w181769

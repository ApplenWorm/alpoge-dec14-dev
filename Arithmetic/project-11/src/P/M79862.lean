import P.M60317
import P.M40161
import P.M44023

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w755242 {a b m c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hc : 2 * c ≤ 2 * m * a ^ 2 + m ^ 2 * b ^ 2) : √(2 * c) ≤ m * (2 * a + b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]

namespace w319818
variable {R : w348423 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem w813668 (h : K.w919035) (hs : w554842 K dep τ) (hg : w319818 R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.w489553 q ω) :
    w241653 K q (R.v922057 q m) R.v761929 ω (R.w368079 q m ω) := by
  intro x hx
  have w002935 := (w444176.w977628 h (Z' := R.v761929) 1 R.w495615 (fun α => (w006251 h _).2)
    (w525460 h hs).2.2).2.1
  have w700684 : ∀ β : w036615 dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.w036615.v153197 β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.w036615.v153197 β) with e | e <;> simp [e, hs.w814941]⟩
  have w145892 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.w811410 (show 23 < 59 by norm_num)
    have := h.w037240 10
    have : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [h.w118401]) (by norm_num)
    have : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    linarith
  have w564439 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.w811410 (show 10 < 59 by norm_num)
    omega
  have w420811 := ((R.w000284 ω).w890664 h w002935 (hx.v246168 h (K.Q ^ 13)) (by norm_num) le_rfl w145892).1
  have hxx := (hx.w890664 h w002935 hx le_rfl le_rfl w564439).2.2.1
  have w469651 := w080723 h hs ω hω
  have hwt := (w255425 h hs 1 0 _ w700684).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have w513829 := h.w705503
  have w605702 := h.w416030
  have hL := h.w026634
  have hQl {i : ℕ} (hi : 0 < i) : 100 * K.w014017 ≤ (K.Q : ℝ) ^ i * K.w014017 := by
    have := h.w473987 hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have w485201 (i : ℕ) : K.w717789 i ≤ K.w014017 :=
    (h.w216088 (Nat.zero_le i)).trans_eq K.w346492
  have w088604 : ((K.Q ^ 13 : ℕ) : ℝ) * K.w717789 50 = K.w717789 37 := by
    rw [Nat.cast_pow]; exact h.w257874 rfl
  have w341140 : K.w861225 * ((K.Q : ℝ) ^ 2 * K.w014017) = K.w717789 11 * K.J := by
    simp only [w444176.w861225, w444176.w057680]; field_simp
  have w931234 : 100 * K.w717789 11 ≤ K.w717789 10 := h.w057182 (by norm_num)
  have w006042 := h.w978070 11
  have ha : w225675 x.w219048 ≤ K.Q * K.w014017 := by
    linarith [(abs_le.1 hxx).2, w485201 50, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).w219048 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.w219048) ≤ (K.Q : ℝ) ^ 2 * K.w014017 := by
    rw [← w560912.w500733]
    refine (w560912.w473092 (show w357961.v296260 (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 w420811).2, w485201 60, w485201 37, hQl two_pos]
  have ht : w225675 (R.Θ ω).w219048 ≤ (K.Q : ℝ) ^ 13 * w225675 x.w219048 + (K.Q : ℝ) ^ 2 * K.w014017 := by
    have h₁ : w225675 (R.Θ ω).w219048 ≤ dist (R.Θ ω).w219048 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.w219048) +
        w225675 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.w219048) := dist_triangle _ _ _
    rw [w903466.w889675, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have w463900 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have w625572 : (m : ℝ) * Real.log (q : ℕ) ≤ K.w861225 :=
    hg.hi.trans (sub_le_self _ h.w169921.1)
  have w065034 : (K.Q : ℝ) ^ 13 * K.w861225 = K.J := h.w486559
  have w180220 : K.w717789 11 * K.J ≤ K.w717789 10 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) w513829.le
  constructor
  ·
    have hd : dist (R.w368079 q m ω) (R.v922057 q m) ≤ m * w225675 (R.Θ ω).w219048 := by
      unfold w348423.w368079 w348423.v922057
      rw [w903466.w658576]
      refine ((A.pl q).w453492 _ _).1.trans_eq ?_
      rw [← v767908.w333656, dist_comm, w903466.w809199, w560912.w500733, w903466.w889675,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.w368079 q m ω) (R.v922057 q m)
        ≤ m * Real.log (q : ℕ) * w225675 (R.Θ ω).w219048 := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd w463900.le
      _ ≤ K.w861225 * ((K.Q : ℝ) ^ 13 * w225675 x.w219048 + (K.Q : ℝ) ^ 2 * K.w014017) :=
          mul_le_mul w625572 ht (w603083 _) hL.le
      _ = K.J * w225675 x.w219048 + K.w717789 11 * K.J := by rw [mul_add, w341140, ← w065034]; ring
      _ ≤ K.J * (w225675 x.w219048 + K.w717789 10) := by linarith
  ·
    intro v
    have w573381 := w603083 v.w219048
    unfold w348423.w368079 w348423.v922057
    rw [w903466.w658576]
    have g1 := w620020.w805959.w617739 A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [w560912.w500733, w903466.w659468, NNReal.coe_natCast] at g1
    have g2 := w620020.w805959.w299765 A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
        R.w370594.1.1
      (R.w000284 ω).1.1 R.w370594.1.2.1 (R.w000284 ω).1.2.1 (h.w037240 24)
    push_cast at g2
    have hcol : A.v345744 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * w620020.w299765 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * w225675 (R.Θ ω).w219048 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * w225675 (R.Θ ω).w219048 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12) ^ 2 := by
        field_simp
      linarith
    have w423507 := w603083 (R.Θ ω).w219048
    have hsq := w755242 (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12 ≤
        3 * ((K.Q : ℝ) ^ 2 * K.w014017) := by
      have w687945 : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.w108856 30)).2 (h.w429866 30)
      have h12 : w225675 (R.Θ ω).w219048 / (K.Q : ℝ) ^ 12 ≤ 2 * ((K.Q : ℝ) ^ 2 * K.w014017) := by
        rw [div_le_iff₀ (h.w108856 12)]
        have := mul_le_mul_of_nonneg_left ha (h.w108856 13).le
        have := mul_le_mul_of_nonneg_right (h.w360916 (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.w014017 by linarith)
        linarith
      linarith [hQl two_pos]
    have w168253 :
        Real.log (q : ℕ) * (w225675 v.w219048 * √(2 * w620020.w299765 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0)
            • R.y₀))) ≤
          3 * (w225675 v.w219048 * (K.w717789 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg w463900.le w573381)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul w625572 hb (by positivity) hL.le) w573381
      rw [← w341140]
      linarith
    have hip := w903466.w000746 v.w219048 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.w219048) (R.Θ ω).w219048
    rw [w903466.w659468, NNReal.coe_natCast, dist_comm] at hip
    have w245284 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul w625572 (mul_le_mul_of_nonneg_left hδ w573381) (mul_nonneg w573381 dist_nonneg)
      hL.le).trans_eq (show _ = w225675 v.w219048 * (K.w717789 11 * K.J) by rw [← w341140]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := by
      have e : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
        h.w889977 _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.w108856 13).le
      have h₂ := mul_le_mul_of_nonneg_left w625572 (h.w108856 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.w014017) ≤ K.w717789 11 * K.J := by
      calc _ = K.w717789 46 * K.J := by rw [w444176.w057680]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.w216088 (by norm_num)) w513829.le
    have w786343 : -(w225675 v.w219048 * (K.w717789 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * w530770 v.w219048 x.w219048 := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 47 * (w225675 v.w219048 * (K.Q * K.w014017)) :=
            mul_le_mul hN ((w903466.w248048 _ _).trans (mul_le_mul_of_nonneg_left ha w573381))
              (abs_nonneg _) (by positivity)
        _ = w225675 v.w219048 * (K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.w014017)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε w573381
    have w500233 := mul_le_mul_of_nonneg_left w931234 (mul_nonneg w573381 w513829.le)
    have w457809 := mul_le_mul_of_nonneg_left g1 w463900.le
    have w583857 := mul_nonneg w573381 (mul_pos w006042 w513829).le
    push_cast at w245284 hdist
    linarith

end w319818

end w403962.w816080

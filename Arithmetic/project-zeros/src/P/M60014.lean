module

public import P.M26907
public import P.M95856

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w117123

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem v620471 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      w668408 w231743.w R.sc' w231743.w246276 w231743.q ∧ w668408 w231743.w R.sc' w231743.w246276 R.q' ∧
      (Fintype.card w231743.w.D : ℝ) * R.q' ≤ R.sc'.τ * w231743.q / 32 := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ?_⟩
  have hB' : 0 ≤ max B 0 := le_max_right _ _
  have w950516 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  refine ⟨(128 * max B 0 + Real.log (Q : ℝ) + 2) ^ 4 + 8, fun w231743 R hx => ?_⟩
  have hS0 : 2 ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2 := by linarith
  have w418287 : (8 : ℝ) ≤ w231743.x := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2) 4]
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  obtain ⟨s, hs0, w122819⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = w231743.x := ⟨√(√w231743.x), Real.sqrt_nonneg _, by
    calc √(√w231743.x) ^ 4 = (√(√w231743.x) ^ 2) ^ 2 := by ring
      _ = w231743.x := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx0.le]⟩
  have hsS : 128 * max B 0 + Real.log (Q : ℝ) + 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hs0 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have spos : 0 < s := by linarith
  have w792959 : 0 ≤ Real.log w231743.x := Real.log_nonneg hx1
  have w463900 : Real.log w231743.x ≤ 4 * s := by
    have h1 : Real.log w231743.x = 4 * Real.log s := by rw [← w122819, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos spos
    linarith
  have hc1 : 1 ≤ c := le_trans R.w146648 R.w931760
  have hT : (100 : ℝ) ≤ w231743.sc.T := w231743.sc.w487912
  have w236722 : w231743.sc.T ≤ w231743.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hh : w231743.sc.T ≤ w231743.h := le_trans w236722 w231743.w370779.w712866
  have w646872 : w231743.h ≤ w231743.h * w231743.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have w898231 : w231743.h ≤ w231743.sc.lo :=
    le_trans w646872 (le_trans (le_self_pow₀ (by nlinarith) (by omega)) w231743.w370779.w406919)
  have w206306 : (1 : ℝ) ≤ w231743.sc.lo := by linarith
  have w726002 : w231743.sc.lo ≤ w231743.sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := R.sc'.ω.S) (f := R.sc'.ω.w)
      (by rw [R.sc'.ω.w654244]; norm_num)
    have hw := R.sc'.w694196 P hP
    rw [R.w830005, R.Y'_eq] at hw
    linarith [hw.1, hw.2]
  have w722820 : (1 : ℝ) ≤ w231743.sc.Y := by linarith
  have w597482 : (0 : ℝ) < w231743.sc.Y := by linarith
  have w292837 : 0 ≤ Real.log w231743.sc.Y := Real.log_nonneg w722820
  have w108215 : Real.log w231743.sc.Y ≤ max B 0 * (4 * s) := by
    have h1 := w231743.w370779.w771002
    have h2 : B * Real.log w231743.x ≤ max B 0 * Real.log w231743.x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) w792959
    have h3 : max B 0 * Real.log w231743.x ≤ max B 0 * (4 * s) := mul_le_mul_of_nonneg_left w463900 hB'
    linarith
  have w543909 : (5 : ℝ) ≤ Q := by exact_mod_cast R.w201351
  have w480655 : (0 : ℝ) < w231743.q := by exact_mod_cast Nat.pos_of_ne_zero w231743.w107780.out
  have w775833 : Real.exp (w231743.x ^ 2) ≤ w231743.q := by
    have := Real.exp_le_exp.mpr w231743.w455381
    rwa [Real.exp_log w480655] at this
  have w125084 : (w231743.w246276 : ℝ) ≤ w231743.x * Real.log w231743.x ^ 2 + 1 := by
    unfold w177254.w246276
    exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have w036682 : (Q : ℝ) * w231743.sc.Y ^ (w231743.w246276 + 4) ≤ w231743.q := by
    refine le_trans ?_ w775833
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hMr : ((w231743.w246276 + 4 : ℕ) : ℝ) ≤ s ^ 4 * (4 * s) ^ 2 + 5 := by
      have w667311 : Real.log w231743.x ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ w792959 w463900 2
      have := mul_le_mul_of_nonneg_left w667311 hx0.le
      push_cast
      rw [w122819]
      linarith
    have w728137 := mul_le_mul hMr w108215 w292837 (by positivity)
    have hx2 : w231743.x ^ 2 = s ^ 8 := by rw [← w122819]; ring
    have e1 : s ^ 7 * (128 * max B 0 + Real.log (Q : ℝ) + 2) ≤ s ^ 7 * s :=
      mul_le_mul_of_nonneg_left hsS (by positivity)
    have hs1 : 1 ≤ s := by linarith
    have h7 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
    have e2 : max B 0 * s ≤ max B 0 * s ^ 7 := mul_le_mul_of_nonneg_left h7 hB'
    have w694113 : Real.log (Q : ℝ) * 1 ≤ Real.log (Q : ℝ) * s ^ 7 :=
      mul_le_mul_of_nonneg_left (by linarith) w950516
    have hP : Real.log (Q : ℝ) + (s ^ 4 * (4 * s) ^ 2 + 5) * (max B 0 * (4 * s)) ≤ s ^ 8 := by
      nlinarith [mul_nonneg hB' hs0, pow_nonneg hs0 7]
    linarith
  have w033232 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n := by simp [w497097.q']
  have w492324 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have w049930 : (1 : ℝ) ≤ w231743.sc.lo ^ 3 := one_le_pow₀ w206306
  have w402867 : (R.q' : ℝ) * w231743.sc.lo ^ 3 ≤ w231743.q := by rw [w033232]; exact R.w488351
  have w579850 : (R.q' : ℝ) ≤ w231743.q := by nlinarith
  have hd : (Fintype.card w231743.w.D : ℝ) ≤ w231743.x := by
    have hdc : (Fintype.card w231743.w.D : ℝ) ≤ w231743.w.w809109 := w231743.w.w949725.w242273
    have w005232 := w231743.w370779.w490487
    have w246520 : Real.log w231743.x ≤ w231743.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 w231743.w.w809109 with h1 | h1
    · have : w231743.w.w809109 ≤ w231743.w.w809109 ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  have w579870 : (0 : ℝ) ≤ Fintype.card w231743.w.D := Nat.cast_nonneg _
  have w119710 : w231743.x ^ 4 ≤ (R.q₀ : ℝ) := by
    have hE : (4 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith [R.w128842]) (Nat.cast_nonneg _)
      linarith [R.w128842]
    calc w231743.x ^ 4 = w231743.x ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ w231743.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hE)
      _ ≤ R.q₀ := R.w313123
  have w081952 : (1 : ℝ) ≤ R.Z := by linarith [R.w472339]
  have w024850 : (R.q₀ : ℝ) ≤ R.Z := by
    have w190203 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ w190203 (by omega)
    have hxp : 1 ≤ w231743.x ^ (4 * (a + 30)) :=
      Real.one_le_rpow hx1 (by linarith [R.w128842])
    have := R.w357577
    nlinarith [mul_le_mul_of_nonneg_left hxp (by linarith : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)))]
  have w251034 : 1 ≤ w908345 := by
    by_contra h0
    have w918091 : w908345 = 0 := by omega
    have := R.sc'.w487912
    have key : ∀ n : ℕ, n = 0 → R.Z ^ n = 1 := fun n hn => by rw [hn, pow_zero]
    rw [R.w120267, key w908345 w918091] at this
    norm_num at this
  have hZT : R.Z ≤ R.sc'.T := by rw [R.w120267]; exact le_self_pow₀ w081952 (by omega)
  have w938553 : (Fintype.card w231743.w.D : ℝ) * Real.log w231743.q ≤ R.sc'.T := by
    have hl := w231743.w141350
    have w881253 : 0 ≤ Real.log w231743.q := le_trans (sq_nonneg _) w231743.w455381
    have h1 : (Fintype.card w231743.w.D : ℝ) * Real.log w231743.q ≤ w231743.x * (2 * w231743.x ^ 2) :=
      mul_le_mul hd hl w881253 hx0.le
    have h2 : w231743.x * (2 * w231743.x ^ 2) ≤ w231743.x ^ 4 :=
      calc w231743.x * (2 * w231743.x ^ 2) = 2 * w231743.x ^ 3 := by ring
        _ ≤ w231743.x * w231743.x ^ 3 := mul_le_mul_of_nonneg_right   (by linarith) (by positivity)
        _ = w231743.x ^ 4 := by ring
    linarith
  have w556062 : w231743.sc.Y ^ w231743.w246276 * w231743.sc.lo ^ 4 ≤ w231743.sc.Y ^ (w231743.w246276 + 4) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) w726002 4) (by positivity)
  have w264462 : w231743.sc.Y ^ w231743.w246276 * w231743.sc.lo ≤ w231743.sc.Y ^ w231743.w246276 * w231743.sc.lo ^ 4 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ w206306 (by norm_num)) (by positivity)
  have w941570 : w231743.sc.Y ^ (w231743.w246276 + 4) ≤ (Q : ℝ) * w231743.sc.Y ^ (w231743.w246276 + 4) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have w130035 : (Q : ℝ) * (w231743.sc.Y ^ w231743.w246276 * w231743.sc.lo ^ 4) ≤ w231743.q :=
    le_trans (mul_le_mul_of_nonneg_left w556062 (by linarith)) w036682
  unfold w668408
  rw [R.Y'_eq, R.w830005]
  refine ⟨⟨by linarith, w938553⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    have hmax := R.w241510
    have w071167 : (w231743.q : ℝ) < R.q' * ((Q : ℝ) * w231743.sc.lo ^ 3) := by
      rw [w033232]; calc (w231743.q : ℝ) < (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 := hmax
        _ = _ := by ring
    have hlhs : w231743.sc.Y ^ w231743.w246276 * w231743.sc.lo * ((Q : ℝ) * w231743.sc.lo ^ 3) ≤ w231743.q := by
      have : w231743.sc.Y ^ w231743.w246276 * w231743.sc.lo * ((Q : ℝ) * w231743.sc.lo ^ 3) =
          (Q : ℝ) * (w231743.sc.Y ^ w231743.w246276 * w231743.sc.lo ^ 4) := by ring
      rw [this]
      exact w130035
    exact (lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs w071167) (by positivity)).le
  · have := Real.log_le_log w492324 w579850
    have hl : (Fintype.card w231743.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card w231743.w.D : ℝ) * Real.log w231743.q :=
      mul_le_mul_of_nonneg_left this w579870
    linarith
  ·
    have w080981 := R.w767447
    have w532975 : R.w390990.β⁻¹ ≤ R.sc'.τ := w080981.1.1.2
    have w975906 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
    have w743982 : 0 < R.w390990.β := by
      refine lt_of_lt_of_le ?_ R.w229732
      have : 0 < w231743.h := by linarith
      positivity
    have w445363 := R.w365417
    have h32 : 32 * w231743.x ^ 2 ≤ (R.q₀ : ℝ) ^ 2 := by
      have hx2 : (32 : ℝ) ≤ w231743.x ^ 2 := by
        have := mul_le_mul w418287 w418287 (by norm_num) hx0.le
        nlinarith
      have e1 : 32 * w231743.x ^ 2 ≤ w231743.x ^ 4 :=
        calc 32 * w231743.x ^ 2 ≤ w231743.x ^ 2 * w231743.x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
          _ = w231743.x ^ 4 := by ring
      have w094685 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
      exact le_trans e1 (le_trans w119710 (le_self_pow₀ w094685 (by norm_num)))
    have w133326 : 0 ≤ w231743.h := by linarith
    have w909999 : R.w390990.β * (32 * w231743.x) ≤ w231743.h := by
      have : w231743.h * w231743.x / (R.q₀ : ℝ) ^ 2 * (32 * w231743.x) ≤ w231743.h := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h32 w133326]
      nlinarith [mul_le_mul_of_nonneg_right w445363 (by linarith : (0 : ℝ) ≤ 32 * w231743.x)]
    have w661679 : w231743.h ≤ w231743.sc.lo ^ 3 := le_trans w898231 (le_self_pow₀ w206306 (by norm_num))
    have w066149 : 32 * (Fintype.card w231743.w.D : ℝ) * R.q' * R.w390990.β ≤ w231743.q := by
      have h1 : 32 * (Fintype.card w231743.w.D : ℝ) * R.q' * R.w390990.β ≤ R.q' * (R.w390990.β * (32 * w231743.x)) := by
        nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 32 * R.q' * R.w390990.β)]
      have h2 : (R.q' : ℝ) * (R.w390990.β * (32 * w231743.x)) ≤ R.q' * w231743.sc.lo ^ 3 :=
        mul_le_mul_of_nonneg_left (le_trans w909999 w661679) w492324.le
      linarith
    have h3 : 32 * (Fintype.card w231743.w.D : ℝ) * R.q' ≤ w231743.q / R.w390990.β := by
      rw [le_div_iff₀ w743982]; exact w066149
    have h4 : w231743.q / R.w390990.β ≤ R.sc'.τ * w231743.q := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right w532975 w480655.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
    linarith

end w920300.w117123

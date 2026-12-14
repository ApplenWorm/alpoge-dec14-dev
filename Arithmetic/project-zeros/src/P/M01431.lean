module

public import P.M26907
public import P.M45825
public import P.M39691

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w560429

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem v761929 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p : R.supp,
      haveI := w231743.w107780
      (∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
        (R.L' p).w820842 3 R.w600635 w231743.w246276 w231743.q R.q' X w698149) ∧
      (R.L' p).v886155 w231743.w246276 (w231743.w246276 / 2) w231743.q ∧ (R.L' p).v886155 w231743.w246276 (w231743.w246276 / 2) R.q' ∧
      ((w231743.w246276 / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 ∧ w231743.w226739 p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ w231743.w226739 p.1 ∧
      (Fintype.card R.w558414 : ℝ) * ((R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹) ≤ w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) / 2 ∧
      0 ≤ w231743.w226739 p.1 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨x₀, w644548⟩ := hF w402844 hc w908345 w066321 c B
  refine ⟨max x₀ 3, fun w231743 R hx p => ?_⟩
  have hx0 : x₀ ≤ w231743.x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ w231743.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, w665042, w901459, hSd, -, -, w877104, hcard, w488933⟩ := w644548 w231743 R hx0
  obtain ⟨h4, hS', w528697, w775833⟩ := hSd p
  haveI := w231743.w107780
  have w081952 : (1 : ℝ) ≤ R.Z := by linarith [R.w472339]
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have w591385 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.two_le
  have ha := R.w128842
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  have hxpos : (0 : ℝ) < w231743.x := by linarith
  have w609369 : w231743.x ^ (120 : ℝ) ≤ w231743.x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w298240 : w231743.x ^ a ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w754139 : w231743.x ^ (120 : ℝ) = w231743.x ^ (120 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have w511248 : (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have w054717 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := one_le_pow₀ (by linarith)
  have w921384 : (R.q₀ : ℝ) ^ 10 * w231743.x ^ (120 : ℕ) ≤ R.Z := by
    calc (R.q₀ : ℝ) ^ 10 * w231743.x ^ (120 : ℕ)
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) := by
          rw [← w754139]; exact mul_le_mul w511248 w609369 (by positivity) (by positivity)
      _ ≤ R.Z := R.w357577
  have w862283 : w231743.x ^ a ≤ R.Z := by
    calc w231743.x ^ a ≤ w231743.x ^ (4 * (a + 30)) := w298240
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) (w054717.trans w511248)
      _ ≤ R.Z := R.w357577
  have w823810 : 0 < Real.log w231743.x := Real.log_pos (by linarith)
  have w463900 : Real.log w231743.x ≤ w231743.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have w254087 : 1 ≤ w231743.w246276 := Nat.one_le_ceil_iff.2 (by positivity)
  have w748497 : (w231743.w246276 : ℝ) ≤ 2 * w231743.x ^ 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ w231743.x * Real.log w231743.x ^ 2 by positivity)
    have w667311 : Real.log w231743.x ^ 2 ≤ w231743.x ^ 2 := pow_le_pow_left₀ w823810.le w463900 2
    have hm : (w231743.w246276 : ℝ) = (⌈w231743.x * Real.log w231743.x ^ 2⌉₊ : ℝ) := rfl
    have w462001 : (1 : ℝ) ≤ w231743.x ^ 3 := one_le_pow₀ hx1
    nlinarith
  have w672795 : w231743.x ^ 3 ≤ w231743.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have w198056 : w231743.x ^ 8 ≤ w231743.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have w973321 : (R.q₀ : ℝ) ^ 3 * 2 ≤ (R.q₀ : ℝ) ^ 10 := by
    have h7 : (2 : ℝ) ^ 7 ≤ (R.q₀ : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) w591385 7
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    rw [show (10 : ℕ) = 3 + 7 from rfl, pow_add]; nlinarith
  have w697676 : (w231743.w246276 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    have w961844 : (0 : ℝ) ≤ w231743.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right w973321 w961844]
  have w394541 : 2 * w231743.x ^ 8 ≤ R.Z := by
    have w961844 : (0 : ℝ) ≤ w231743.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right w973321 w961844, one_le_pow₀ (M₀ := ℝ) (show (1:ℝ) ≤ R.q₀ by linarith) (n := 3)]
  have w176121 : (w231743.w246276 : ℝ) ≤ R.Z := by
    have : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have w934531 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ w081952 (by norm_num)
  have w460004 := (R.pl p.1 p.2).w982104
  have w158248 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have w094685 : (1 : ℝ) ≤ R.q₀ := by linarith
    rcases (R.mem_supp p.1).1 p.2 with ⟨-, h⟩ | h
    · have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h
      exact this.trans (pow_le_pow_right₀ w094685 (by norm_num))
    · have hQ : ((p.1.1.P : ℕ) : ℝ) ≤ R.q₀ := by
        have h1 : (p.1.1.P : ℕ) ≤ R.q₀ := by
          rw [h]; exact le_of_lt (lt_of_le_of_lt R.w423972 R.w101647)
        exact_mod_cast h1
      exact hQ.trans (le_self_pow₀ w094685 (by norm_num))
  have w094430 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (p.1.1.P : ℕ))
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have hh : 0 < w231743.h := lt_of_lt_of_le (pow_pos (by linarith) _) R.w723118
  have ha₀ : 0 < w231743.a₀ := mul_pos hh hxpos
  have hβ : (R.L' p).g.β = w231743.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show (R.L' p).g.β = R.β from R.w174129 p.1 p.2, R.β_eq]; rfl
  have w497236 : w231743.w226739 p.1 = w231743.w246276 * w231743.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have w252251 : 0 ≤ w231743.w226739 p.1 := by rw [w497236]; positivity
  have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have w405129 : (R.L' p).g.β ≤ w231743.w226739 p.1 := by
    rw [hβ, w497236]
    calc w231743.a₀ / (R.q₀ : ℝ) ^ 3 ≤ w231743.a₀ / ((p.1.1.P : ℕ) : ℝ) := div_le_div_of_nonneg_left ha₀.le w094430 w158248
      _ ≤ w231743.w246276 * w231743.a₀ / ((p.1.1.P : ℕ) : ℝ) := by
          gcongr; exact le_mul_of_one_le_left ha₀.le (by exact_mod_cast w254087)
  have w485089 : w231743.w226739 p.1 ≤ ((R.L' p).A : ℝ) := by
    have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z := by
      show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
      rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]; rfl
    rw [hA, hβ, w497236]
    calc w231743.w246276 * w231743.a₀ / ((p.1.1.P : ℕ) : ℝ) ≤ w231743.w246276 * w231743.a₀ := div_le_self (by positivity) hP1
      _ = (w231743.w246276 * (R.q₀ : ℝ) ^ 3) * (w231743.a₀ / (R.q₀ : ℝ) ^ 3) := by field_simp
      _ ≤ R.Z * (w231743.a₀ / (R.q₀ : ℝ) ^ 3) := mul_le_mul_of_nonneg_right w697676 (by positivity)
      _ = w231743.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z := by ring
  refine ⟨fun X w698149 w073787 => ?_, ?_, hS', ?_, w485089, w405129, ?_, w252251⟩
  · have w110546 : (Fintype.card w231743.w.D : ℝ) ≤ R.Z := by
      have hP := (R.pl p.1 p.2).pow_le
      have h5 : (Fintype.card w231743.w.D : ℝ) < (5 : ℝ) ^ Fintype.card w231743.w.D := by
        exact_mod_cast Nat.lt_pow_self (by norm_num)
      have w095809 : (5 : ℝ) ^ Fintype.card w231743.w.D ≤ ((p.1.1.P : ℕ) : ℝ) ^ Fintype.card w231743.w.D :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast w460004) _
      linarith
    have w190203 : (0 : ℝ) < w231743.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w231743.q)
    have w944487 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
    have hlq : 0 ≤ Real.log w231743.q := by linarith [w231743.w455381, sq_nonneg w231743.x]
    have w257104 : Real.log w231743.q ≤ R.Z := by
      have h2 : w231743.x ^ 2 ≤ w231743.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
      have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have w423175 : (2 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := by linarith
      have h3 : 2 * w231743.x ^ (120 : ℕ) ≤ (R.q₀ : ℝ) ^ 10 * w231743.x ^ (120 : ℕ) :=
        mul_le_mul_of_nonneg_right w423175 (by positivity)
      linarith [w231743.w141350]
    have w094024 : (w231743.I : ℝ) ≤ R.Z := w231743.w420302.trans w862283
    have hτ1 : R.sc'.τ ≤ 1 := by
      have h1 := R.sc'.w840497
      have he := R.sc'.w174030
      have hT := R.sc'.w487912
      have he0 := R.sc'.w126749
      have h2 : R.sc'.e / R.sc'.T ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : 1 / R.sc'.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have h3 : (R.sc'.e / R.sc'.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h2
      linarith
    have w226118 : Real.log R.q' ≤ Real.log w231743.q ∨ Fintype.card w231743.w.D = 0 := by
      rcases Nat.eq_zero_or_pos (Fintype.card w231743.w.D) with h0 | h0
      · exact Or.inr h0
      · left
        apply Real.log_le_log w944487
        have w877507 : (Fintype.card w231743.w.D : ℝ) * R.q' ≤ w231743.q := by
          have h1 : R.sc'.τ * w231743.q / 32 ≤ w231743.q := by
            have := mul_le_mul_of_nonneg_right hτ1 w190203.le
            linarith
          exact w877104.trans h1
        have : (1 : ℝ) ≤ Fintype.card w231743.w.D := by exact_mod_cast h0
        exact (le_mul_of_one_le_left w944487.le this).trans w877507
    have htop : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      unfold w541013.top
      push_cast
      have w736493 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ w081952 (by norm_num)).trans (Nat.le_ceil _)
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 w736493
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ (((R.L' p).P : ℕ) : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
          apply pow_le_pow_left₀ (Real.exp_pos 1).le
          have he := Real.exp_one_lt_d9
          have : (5 : ℝ) ≤ (((R.L' p).P : ℕ) : ℝ) := by exact_mod_cast w460004
          linarith
    refine ⟨w254087, w176121, w073787, ?_, ?_, ?_, ?_, w665042, w901459, w877104, ?_, w528697⟩
    · show ((Fintype.card (Fin w231743.I) : ℕ) : ℝ) ≤ R.Z ^ 3
      rw [Fintype.card_fin]; linarith
    · exact hcard.trans w934531
    · exact w488933.trans w934531
    · show (Fintype.card (Fin w231743.I) : ℝ) * Fintype.card w231743.w.D * Real.log R.q' ≤ R.Z ^ 3
      simp only [Fintype.card_fin]
      rcases w226118 with h | h
      · have key : ∀ i w396367 l l' z : ℝ, 0 ≤ i → 0 ≤ w396367 → 0 ≤ l → l' ≤ l → i ≤ z → w396367 ≤ z → l ≤ z →
            i * w396367 * l' ≤ z ^ 3 := by
          intro i w396367 l l' z hi w223204 hl hll w751113 w441784 w475613
          have hz : 0 ≤ z := le_trans hi w751113
          have h1 : i * w396367 * l' ≤ i * w396367 * l := mul_le_mul_of_nonneg_left hll (mul_nonneg hi w223204)
          have h2 : i * w396367 ≤ z * z := mul_le_mul w751113 w441784 w223204 hz
          have h3 : i * w396367 * l ≤ z * z * z := mul_le_mul h2 w475613 hl (mul_nonneg hz hz)
          calc i * w396367 * l' ≤ z * z * z := h1.trans h3
            _ = z ^ 3 := by ring
        exact key _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlq h w094024 w110546 w257104
      · have h0 : (Fintype.card w231743.w.D : ℝ) = 0 := Nat.cast_eq_zero.2 h
        calc (w231743.I : ℝ) * Fintype.card w231743.w.D * Real.log R.q' = 0 := by rw [h0]; ring
          _ ≤ R.Z ^ 3 := pow_nonneg (zero_le_one.trans w081952) 3
    · have h1 : ((w231743.q * (R.L' p).Υ : ℕ) : ℝ) ≤ ((R.L' p).top : ℝ) := by
        push_cast; exact w775833.trans htop
      exact_mod_cast h1
  · obtain ⟨s1, s2, w624511⟩ := h4
    have w633170 : 5 ≤ (R.L' p).P := w460004
    have w053036 : 1 ≤ (R.L' p).Υ := Nat.one_le_pow _ _ (by omega)
    refine ⟨?_, ?_, w624511⟩
    · have w787792 : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast w053036
      have w190203 : (0 : ℝ) ≤ w231743.q := Nat.cast_nonneg _
      rcases le_or_gt 0 ((R.L' p).sc.Y ^ w231743.w246276) with hY | hY
      · have : ((R.L' p).Υ : ℝ) ^ 2 ≤ ((R.L' p).Υ :    ℝ) ^ 4 := pow_le_pow_right₀ w787792 (by norm_num)
        nlinarith
      · nlinarith [sq_nonneg ((R.L' p).Υ : ℝ)]
    · have hP1 : 1 ≤ (R.L' p).P := by omega
      calc (R.L' p).P ^ (w231743.w246276 / 2) * (R.L' p).Υ ^ 2 ≤ (R.L' p).P ^ w231743.w246276 * (R.L' p).Υ ^ 4 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (Nat.div_le_self _ _)) (Nat.pow_le_pow_right w053036 (by norm_num))
        _ ≤ w231743.q := s2
  · have : (((w231743.w246276 / 2 : ℕ) : ℕ) : ℝ) ≤ w231743.w246276 := by exact_mod_cast Nat.div_le_self _ _
    change (((w231743.w246276 / 2 : ℕ) : ℕ) : ℝ) ≤ R.Z ^ 3
    linarith
  · have w418287 : w231743.x ^ (-8 : ℝ) = (w231743.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hxpos.le]; norm_cast
    have w247349 : 0 < R.Z := by linarith
    change (Fintype.card R.w558414 : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹) ≤ _
    rw [w418287]
    calc (Fintype.card R.w558414 : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹)
        ≤ R.Z * (w231743.w226739 p.1 * (R.Z ^ 2)⁻¹) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right w405129 (by positivity)) (by rw [hβ]; positivity)
            (by linarith)
      _ = w231743.w226739 p.1 / R.Z := by field_simp
      _ ≤ w231743.w226739 p.1 / (2 * w231743.x ^ 8) := div_le_div_of_nonneg_left w252251 (by positivity) w394541
      _ = w231743.w226739 p.1 * (w231743.x ^ 8)⁻¹ / 2 := by field_simp

end w920300.w560429

end

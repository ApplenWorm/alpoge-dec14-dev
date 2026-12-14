module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M71756
public import P.M16091
public import P.M58647
public import P.M17051

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w123772 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → w189047)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    ∃ (w872185 : ∀ α, w551197 w sc q ((w134067 (a α) (1 / 2)).w321324 h η))
      (w791017 : ∀ α, w551197 w sc q₂ ((w620148 (a α) (1 / 2)).w321324 h η)),
    (∀ α, w648824.w464626 (w872185 α)) ∧ (∀ α, w648824.w464626 (w791017 α)) ∧
    w623087 (w648824.w581646 (1 / 2) (fun _ : σ => q₂) Y.y) (w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w791017 α).tow889322))
      ((e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨w281512, hG⟩ := w016387.w825736 hH
  refine ⟨max w281512 20, fun ce hce => ?_⟩
  obtain ⟨cG, w344235⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  have w219738 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have w678454 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have w568790 := w344235 c (le_trans (le_max_left _ _) hc)
  have w285456 : (100 : ℝ) ≤ Θ := H.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w285456
  have w462571 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 w678454) H.step.pow_le
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w362322 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ w650868 (by norm_num)) w462571
  have w327485 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have w889606 : w648824.w841544 sc := by
    unfold w648824.w841544
    refine ⟨?_, le_trans H.step.w370372 key, ?_⟩
    · calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ w650868 (by norm_num)
        _ ≤ sc.T := w462571
    · rw [H.w370779.w314360, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg w404670.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 w219738)
  have w940100 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w552110 : (q₃ : ℝ) ≤ q₁' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) H.w014003
  have w456610 : (q₁' : ℝ) ≤ q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) H.w104736
  have w779590 : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) H.w016430
  have w840803 : (q₃ : ℝ) ≤ q₂ := w552110.trans w456610
  have w885958 : (q₃ : ℝ) ≤ q := w840803.trans w779590
  have w190203 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have w373966 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have w256731 : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) w373966.le) H.w016430
  have hlq : Real.log q ≤ Θ := H.w221366
  have w269661 : Real.log q₂ ≤ Θ := (Real.log_le_log w373966 w779590).trans H.w221366
  have w154330 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) H.w370779.w712866
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le h1)
      _ ≤ Θ := H.step.hT
  have w203211 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, w128625, w587115⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le w404670 (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one w404670.le; linarith
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le w404670 (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) w404670.ne'
      _ ≤ 1 + Θ := by linarith
  have w815254 : 0 < N := Nat.cast_pos.mp w128625
  obtain ⟨Q, w307765, hQ, w922543⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos w815254 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w404670.le hN1 10) w190203.le
    · push_cast
      rw [Real.log_mul w190203.ne' (pow_ne_zero _ w128625.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨w307765.ne'⟩
  have w332728 : (0 : ℝ) < Q := Nat.cast_pos.mpr w307765
  obtain ⟨Q₂, w201064, hQ₂, w563167⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos w307765 (pow_pos w815254 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w404670.le hN1 10) w332728.le
    · push_cast
      rw [Real.log_mul w332728.ne' (pow_ne_zero _ w128625.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨w201064.ne'⟩
  have w497336 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w787778 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w486214 : (q₃ : ℝ) ≤ Q := w885958.trans (le_trans (le_mul_of_one_le_right w190203.le w957931) hQ)
  have w162440 : (q₃ : ℝ) ≤ Q₂ := w486214.trans (le_trans (le_mul_of_one_le_right w332728.le w957931) hQ₂)
  have w049990 : ∀ P : w189047, P.v364617 m 0 (w355499 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.w321324 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : w551197 w sc Q' f, w648824.w464626 ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (w568790 Θ B x w sc h η (Fintype.card σ) m q₃ H.w370779 H.step H.w206267 H.w909486 P hP).1 Q' h1 h2
  have w248707 : ∀ P : w189047, P.v364617 m 0 (w355499 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.w321324 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.w514595 sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (w568790 Θ B x w sc h η (Fintype.card σ) m q₃ H.w370779 H.step H.w206267 H.w909486 P hP).2 Q' h1
      (h2.trans w910656)
  have ha := H.w191703
  obtain ⟨ζ, hζ, w752278⟩ := Y.w305471
  suffices w036682 : ∀ (am ar : σ → ℕ → ℝ → ℝ≥0),
      am = (fun α j μ => min ((a α).w321324 h η j μ) (1 / 2)) →
      ar = (fun α j μ => (a α).w321324 h η j μ - 1 / 2) →
      ∃ (w872185 : ∀ α, w551197 w sc q (am α)) (w791017 : ∀ α, w551197 w sc q₂ (ar α)),
        (∀ α, w648824.w464626 (w872185 α)) ∧ (∀ α, w648824.w464626 (w791017 α)) ∧
        w623087 (w648824.w581646 (1 / 2) (fun _ : σ => q₂) Y.y)
          (w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w791017 α).tow889322))
          ((e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card σ)) by
    exact w036682 (fun α => (w134067 (a α) (1 / 2)).w321324 h η) (fun α => (w620148 (a α) (1 / 2)).w321324 h η)
      (funext fun α => w255512.w650219 _ _ _ _) (funext fun α => w255512.w562361 _ _ _ _)
  intro am ar ham w870350
  subst ham w870350
  choose w872185 w124710 using fun α => w049990 _ (w255512.w189786 (ha α) (1 / 2)) _
    (w255512.w650219 (a α) (1 / 2) h η) q w885958 hlq
  choose w791017 w446229 using fun α => w049990 _ (w255512.w791517 (ha α) (1 / 2)) _
    (w255512.w562361 (a α) (1 / 2) h η) q₂ w840803 w269661
  choose w595952 w681382 using fun α => w049990 _ (w255512.w791517 (ha α) (1 / 2)) _
    (w255512.w562361 (a α) (1 / 2) h η) q w885958 hlq
  choose w704485 w400598 using fun α => w049990 _ (w255512.w820370 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (w255512.w906014 (1 / 2) (a α) h η) q w885958 hlq
  choose w262807 w765011 using fun α => w049990 _ (w255512.w477993 (ha α) (w255512.w189786 (ha α) (1 / 2))) _
    (w255512.w735198 (a α) (1 / 2) h η) q w885958 hlq
  choose w772550 w809160 using fun α => w049990 _ (w255512.w477993 (ha α) (w255512.w791517 (ha α) (1 / 2))) _
    (w255512.w395411 (a α) (1 / 2) h η) q w885958 hlq
  have w272514 := fun α => And.intro (w248707 _ (ha α) _ rfl Q w486214 w497336)
    (And.intro (w248707 _ (w255512.w189786 (ha α) (1 / 2)) _ (w255512.w650219 (a α) (1 / 2) h η) Q w486214 w497336)
      (w248707 _ (w255512.w791517 (ha α) (1 / 2)) _ (w255512.w562361 (a α) (1 / 2) h η) Q w486214 w497336))
  have w213186 := fun α => And.intro
    (w248707 _ (w255512.w820370 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (w255512.w906014 (1 / 2) (a α) h η) Q w486214 w497336)
    (And.intro (w248707 _ (w255512.w477993 (ha α) (w255512.w189786 (ha α) (1 / 2))) _
        (w255512.w735198 (a α) (1 / 2) h η) Q w486214 w497336)
      (w248707 _ (w255512.w477993 (ha α) (w255512.w791517 (ha α) (1 / 2))) _
        (w255512.w395411 (a α) (1 / 2) h η) Q w486214 w497336))
  have w402946 := fun α => w248707 _ (w255512.w189786 (ha α) (1 / 2)) _
    (w255512.w650219 (a α) (1 / 2) h η) Q₂ w162440 w787778
  have w449749 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.w487912
    norm_num at h1 ⊢
    linarith
  have hsplit := w648824.w259314 (w := w) (sc := sc) (q := fun _ : σ => q) (q' := fun _ : σ => q₂)
    (Q := fun _ : σ => Q) (a := fun α => (a α).w321324 h η) (θ := 1 / 2) w449749 (by norm_num) w889606 w940100
    ζ w872185 w791017 w595952 hζ w124710 w446229 w681382 w704485 w262807 w772550 w400598 w765011 w809160 (fun _ => w256731) (fun _ => hQ) (fun _ => w497336)
    w272514 w213186 (fun _ : σ => Q₂) (fun _ => hQ₂) (fun _ => w787778) w402946
  have w623877 := w648824.w623087.w581646 (q' := fun _ : σ => q₂) (1 / 2) w752278
  have w032394 : w648824.w729643 sc ≤ w648824.v670591 sc 9 := by
    unfold w648824.w729643 w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  refine ⟨w872185, w791017, w124710, w446229, fun X hX => ?_⟩
  refine (dist_triangle _ ((w648824.w581646 (1 / 2) (fun _ : σ => q₂) (w889322.v361912 fun α => (ζ α).tow889322)).Y X) _).trans
    ((add_le_add (w623877 X hX) (hsplit X hX)).trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right w032394 hs)

end w920300.v599355.w594127

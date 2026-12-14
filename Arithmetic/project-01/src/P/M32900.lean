module

public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.v724198

theorem w654009 {α : Type} {S T : Finset α} (hT : T ⊆ S) (w713276 : T.Nonempty) {f : α → ℝ}
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    |(𝔼 a ∈ S, f a) - 𝔼 a ∈ T, f a| ≤ (S.card - T.card) / S.card := by
  classical
  have ht : (0 : ℝ) < T.card := by exact_mod_cast w713276.card_pos
  have w082701 : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hT
  have hs : (0 : ℝ) < S.card := ht.trans_le w082701
  have bound : ∀ U : Finset α, 0 ≤ ∑ a ∈ U, f a ∧ ∑ a ∈ U, f a ≤ U.card := fun U =>
    ⟨Finset.sum_nonneg fun a _ => h0 a, by simpa using Finset.sum_le_card_nsmul U f 1 fun a _ => h1 a⟩
  obtain ⟨x0, x1⟩ := bound T
  obtain ⟨w253539, w223984⟩ := bound (S \ T)
  rw [Finset.cast_card_sdiff hT] at w223984
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← Finset.sum_sdiff hT,
    div_sub_div _ _ hs.ne' ht.ne', abs_div, abs_of_pos (mul_pos hs ht), div_le_div_iff₀ (mul_pos hs ht) hs]
  have key : |(∑ a ∈ S \ T, f a + ∑ a ∈ T, f a) * T.card - S.card * ∑ a ∈ T, f a| ≤ (S.card - T.card) * T.card :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  calc _ ≤ (S.card - T.card) * T.card * (S.card : ℝ) := by gcongr
    _ = _ := by ring

def w532904 (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun a := ((a : ℕ) : ZMod q)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv a := Fin.ext (ZMod.val_cast_of_lt a.2)
  right_inv x := ZMod.natCast_zmod_val x

theorem w485665 (q : ℕ) [NeZero q] (c : ℤ) (f : ℤ → ℝ) :
    (𝔼 x : ZMod q, f (x.val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), f a := by
  refine Finset.expect_nbij (fun x => x.val + c) (fun x _ => ?_) (fun _ _ => rfl) (fun x _ y _ h => ?_) fun a ha => ?_
  · have := ZMod.val_lt x
    rw [Finset.mem_Ico]
    omega
  · exact ZMod.val_injective q (Nat.cast_injective (add_right_cancel h))
  · obtain ⟨h, h'⟩ : c ≤ a ∧ a < c + q := by simpa using ha
    refine ⟨((a - c : ℤ) : ZMod q), by simp, ?_⟩
    simp only [ZMod.val_intCast]
    rw [Int.emod_eq_of_lt (by omega) (by omega), sub_add_cancel]

theorem w424424 (m k : ℕ) [NeZero m] [NeZero k] (c : ℤ) (f : ℤ → ℝ) :
    (𝔼 x : ZMod m × ZMod k, f (x.1.val + m * x.2.val + c)) = 𝔼 a ∈ Finset.Ico c (c + m * k), f a := by
  have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  refine Finset.expect_nbij (fun x => x.1.val + m * x.2.val + c) (fun x _ => ?_) (fun _ _ => rfl)
    (fun x _ y _ h => ?_) fun a ha => ?_
  · have h₁ : (x.1.val : ℤ) < m := by exact_mod_cast ZMod.val_lt x.1
    have h₂ : (x.2.val : ℤ) + 1 ≤ k := by exact_mod_cast ZMod.val_lt x.2
    rw [Finset.mem_Ico]
    exact ⟨le_add_of_nonneg_left (by positivity), by nlinarith⟩
  · have e : x.1.val + m * x.2.val = y.1.val + m * y.2.val := by exact_mod_cast add_right_cancel h
    have e₁ : x.1 = y.1 := by simpa using congrArg (Nat.cast : ℕ → ZMod m) e
    rw [e₁, add_right_inj, Nat.mul_right_inj (NeZero.ne m)] at e
    exact Prod.ext e₁ (ZMod.val_injective k e)
  · obtain ⟨h, h'⟩ : c ≤ a ∧ a < c + m * k := by simpa using ha
    refine ⟨(((a - c : ℤ) : ZMod m), (((a - c) / m : ℤ) : ZMod k)), by simp, ?_⟩
    simp only [ZMod.val_intCast]
    rw [Int.emod_eq_of_lt (a := (a - c) / m) (Int.ediv_nonneg (by omega) hm.le)
      (Int.ediv_lt_of_lt_mul hm (by linarith)), Int.emod_add_mul_ediv, sub_add_cancel]

theorem w151519 {A B Q M : ℕ} (hQ : 1 ≤ Q) (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q) {f : ℤ → ℝ}
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    |(𝔼 a ∈ Finset.Ico (-(A + Q * B) : ℤ) (-(A + Q * B) + Q * (2 * B + 1 : ℕ)), f a) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, f a| ≤ (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Q * B := ⟨_, rfl⟩
  have e : (-(A + Q * B) + Q * (2 * B + 1 : ℕ) : ℤ) = N + Q - A := by rw [hN]; push_cast; ring
  rw [e, ← Nat.cast_mul, ← hN]
  rw [← hN] at h₁ h₂
  have hT := w654009 (S := Finset.Ico (-(A + M) : ℤ) (M + Q + 1)) (T := Finset.Ico (-(A + N)) (N + Q - A))
    (Finset.Ico_subset_Ico (by omega) (by omega)) (Finset.nonempty_Ico.2 (by omega)) h0 h1
  have hS := w654009 (S := Finset.Ico (-(A + M) : ℤ) (M + Q + 1)) (T := Finset.Icc (-M) M)
    (fun a ha => by rw [Finset.mem_Icc] at ha; rw [Finset.mem_Ico]; omega) (Finset.nonempty_Icc.2 (by omega)) h0 h1
  have w441057 : (Finset.Ico (-(A + M) : ℤ) (M + Q + 1)).card = 2 * M + A + Q + 1 := by rw [Int.card_Ico]; omega
  have w908345 : (Finset.Ico (-(A + N) : ℤ) (N + Q - A)).card = 2 * N + Q := by rw [Int.card_Ico]; omega
  have cS : (Finset.Icc (-M : ℤ) M).card = 2 * M + 1 := by rw [Int.card_Icc]; omega
  rw [w441057, w908345, abs_sub_comm] at hT
  rw [w441057, cS] at hS
  refine ((abs_sub_le _ _ _).trans (add_le_add hT hS)).trans ?_
  have h₂' : (M : ℝ) ≤ N + Q := by exact_mod_cast h₂
  rw [← add_div]
  push_cast
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith [(by positivity : (0 : ℝ) ≤ M + A + Q)])

open Classical in
theorem w043525 (q : ℕ) [NeZero q] (v : ℤ) :
    ((Finset.univ.filter fun x : ZMod q => (((x + v).val : ℕ) : ℤ) ≠ x.val + v).card : ℝ) ≤ |(v : ℝ)| := by
  have h : (Finset.univ.filter fun x : ZMod q => (((x + v).val : ℕ) : ℤ) ≠ x.val + v).card ≤
      (Finset.Ico (0 : ℤ) (-v) ∪ Finset.Ico (q - v) q).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.val : ℤ)) (fun x hx => ?_) fun x _ y _ h => ?_
    · have w713276 : (((x + v).val : ℕ) : ℤ) ≠ x.val + v := by simpa using hx
      have hx := ZMod.val_lt x
      by_contra hn
      have w660186 : 0 ≤ (x.val : ℤ) + v ∧ (x.val : ℤ) + v < q := by
        simp only [Finset.coe_union, Finset.coe_Ico, Set.mem_union, Set.mem_Ico] at hn
        omega
      refine w713276 ?_
      rw [← Int.emod_eq_of_lt w660186.1 w660186.2, ← ZMod.val_intCast]
      simp
    · exact ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)
  have h' := h.trans (Finset.card_union_le _ _)
  rw [Int.card_Ico, Int.card_Ico] at h'
  have e : (-v - 0).toNat + (q - (q - v)).toNat = v.natAbs := by omega
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast e ▸ h'

theorem w883345 {x D : ℝ} (hD : 2 ≤ D) (hx : D ^ 2 ≤ x) {A B Q M k : ℕ} (hA : A = ⌊x * D⌋₊) (hQ : Q = ⌊x⌋₊)
    (hB : B = ⌊x ^ 2 / Q⌋₊) (hM : M = ⌊x ^ 2⌋₊) (hk : (2 * A + 1) / Q = k) :
    (1 ≤ A ∧ 1 ≤ B ∧ Q * B ≤ M ∧ M ≤ Q * B + Q) ∧ D / 2 ≤ k ∧ (Q : ℝ) / (2 * A + 1 : ℕ) ≤ 1 / D ∧
      (k : ℝ) / (2 * B + 1 : ℕ) ≤ 6 / D ∧ (2 * A + 3 * Q + 1 : ℝ) / (M + 1) ≤ 6 / D ∧
      (B : ℝ) / (2 * A + 1 : ℕ) ≤ 2 / D := by
  have hD0 : 0 < D := by linarith
  have w501123 : 4 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hxD : x ≤ x * D := by nlinarith
  have A₁ : (A : ℝ) ≤ x * D := hA ▸ Nat.floor_le (by positivity)
  have A₂ : x * D < A + 1 := hA ▸ Nat.lt_floor_add_one _
  have Q₁ : (Q : ℝ) ≤ x := hQ ▸ Nat.floor_le hx0.le
  have Q₂ : x < Q + 1 := hQ ▸ Nat.lt_floor_add_one _
  have w307765 : (0 : ℝ) < Q := by linarith
  have B₁ : (B : ℝ) * Q ≤ x ^ 2 := (le_div_iff₀ w307765).1 (hB ▸ Nat.floor_le (by positivity))
  have B₂ : x ^ 2 < (B + 1) * Q := (div_lt_iff₀ w307765).1 (hB ▸ Nat.lt_floor_add_one _)
  have B₃ : x < B + 1 := by nlinarith
  have B₄ : (B : ℝ) ≤ 2 * x := by nlinarith
  have M₁ : (M : ℝ) ≤ x ^ 2 := hM ▸ Nat.floor_le (by positivity)
  have M₂ : x ^ 2 < M + 1 := hM ▸ Nat.lt_floor_add_one _
  have k₁ : (Q : ℝ) * k ≤ 2 * A + 1 := by exact_mod_cast hk ▸ Nat.mul_div_le (2 * A + 1) Q
  have k₂ : (2 * A + 1 : ℝ) < Q * (k + 1) := by
    exact_mod_cast hk ▸ Nat.lt_mul_div_succ (2 * A + 1) (show 0 < Q by exact_mod_cast w307765)
  have k₃ : (k : ℝ) ≤ 6 * D := by nlinarith
  have k₄ : D < k + 1 := by nlinarith
  push_cast
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by linarith, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ A by linarith)
  · exact_mod_cast (show (1 : ℝ) ≤ B by linarith)
  · exact hM ▸ Nat.le_floor (by push_cast; linarith)
  · exact_mod_cast (show (M : ℝ) ≤ Q * B + Q by linarith)
  all_goals rw [div_le_div_iff₀ (by positivity) hD0]
  · linarith [mul_le_mul_of_nonneg_right Q₁ hD0.le]
  · linarith [mul_le_mul_of_nonneg_right k₃ hD0.le]
  · calc (2 * A + 3 * Q + 1 : ℝ) * D ≤ 6 * (x * D) * D := by gcongr; linarith
      _ = 6 * (x * D ^ 2) := by ring
      _ ≤ 6 * (x * x) := by gcongr
      _ ≤ 6 * (M + 1) := by linarith
  · linarith [mul_le_mul_of_nonneg_right B₄ hD0.le]

theorem w882061 {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) : Real.binEntropy q ≤ 2 * √q := by
  have first : q * Real.log q⁻¹ ≤ 2 * √q - 2 * q := by
    rcases h₀.eq_or_lt with rfl | h
    · simp
    have hs : 0 < √q := Real.sqrt_pos.2 h
    have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [← Real.sqrt_inv, Real.log_sqrt (inv_pos.2 h).le, Real.sqrt_inv] at hl
    have e : q * (√q)⁻¹ = √q := by rw [← div_eq_mul_inv, Real.div_sqrt]
    nlinarith
  have second : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
    rcases h₁.eq_or_lt with rfl | h
    · simp
    have hs : 0 < 1 - q := sub_pos.2 h
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hs)) hs.le
    rw [mul_sub, mul_inv_cancel₀ hs.ne'] at hl
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [Real.log_inv] at first second
  linarith

end w357961.w080701.v724198

import P.M38676

set_option autoImplicit false

noncomputable section
namespace w018216.w052580
open Finset Real

variable {K : Type} [Field K] {r m : ℕ}

def v629579 (y : Fin (m + 3) → K) (i : Fin (m + 3)) : K := (y i - y 1) * (y 2 - y 0) / ((y i - y 0) * (y 2 - y 1))

def v456095 (k : Fin m) : Fin (m + 3) := k.succ.succ.succ

def w929441 (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K := ∏ k, (y (τ (.inl k)) - y (τ (.inr k)))

def w049545 (y : Fin (m + 3) → K) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : K :=
  (∏ i, ∏ j ∈ Ioi i, (y (τ (.inl j)) - y (τ (.inl i)))) * ∏ i, ∏ j ∈ Ioi i, (y (τ (.inr j)) - y (τ (.inr i)))

def v563462 (y : Fin (m + 3) → K) : K := (y 2 - y 0) * (y 1 - y 0) / (y 2 - y 1)

def v668546 (y : Fin (m + 3) → K) : K := v563462 y ^ (m + 1) / (∏ k : Fin (m + 2), (y k.succ - y 0)) ^ 2

theorem w899478 : (2 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (1 : Fin (m + 2))
theorem w982421 : (1 : Fin (m + 3)) ≠ 0 := Fin.succ_ne_zero (0 : Fin (m + 2))
theorem w953974 : (2 : Fin (m + 3)) ≠ 1 := fun h =>
  Fin.succ_ne_zero (0 : Fin (m + 1)) (Fin.succ_injective _ h)
theorem w375238 (k : Fin m) : 1 < v456095 k := by
  rw [Fin.lt_def]; simp [v456095]

variable {y : Fin (m + 3) → K} (hy : Function.Injective y)
include hy

theorem w988767 {i j : Fin (m + 3)} (h : i ≠ j) : y i - y j ≠ 0 := sub_ne_zero.2 (hy.ne h)

theorem w623501 : v563462 y ≠ 0 :=
  div_ne_zero (mul_ne_zero (w988767 hy w899478) (w988767 hy w982421)) (w988767 hy w953974)

theorem w853437 : v668546 y ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (w623501 hy)) (pow_ne_zero _ (prod_ne_zero_iff.2 fun k _ => w988767 hy k.succ_ne_zero))

theorem w454022 {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) :
    v629579 y i - v629579 y j = v563462 y * (y i - y j) / ((y i - y 0) * (y j - y 0)) := by
  have h1 := w988767 hy hi
  have h2 := w988767 hy hj
  have h3 := w988767 hy w953974
  rw [v629579, v629579, v563462]
  field_simp
  ring

theorem w415905 {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) : v629579 y i - v629579 y j ≠ 0 := by
  rw [w454022 hy hi hj]
  exact div_ne_zero (mul_ne_zero (w623501 hy) (w988767 hy h)) (mul_ne_zero (w988767 hy hi) (w988767 hy hj))

omit hy in
theorem w754650 : v629579 y 0 = 0 := by simp [v629579]

omit hy in
theorem w014733 : v629579 y 1 = 0 := by simp [v629579]

theorem w853799 : v629579 y 2 = 1 := by
  rw [v629579, mul_comm]
  exact div_self (mul_ne_zero (w988767 hy w899478) (w988767 hy w953974))

theorem w591700 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (k : Fin r) : y (τ (.inl k)) - y (τ (.inr k)) ≠ 0 :=
  w988767 hy (τ.injective.ne Sum.inl_ne_inr)

theorem w879795 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : w929441 y τ ≠ 0 := prod_ne_zero_iff.2 fun k _ => w591700 hy τ k

theorem w033771 (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) (i : Fin r) :
    ∀ j ∈ Ioi i, y (f j) - y (f i) ≠ 0 := fun _ hj => w988767 hy (hf.ne (mem_Ioi.1 hj).ne')

theorem w576385 (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) : w049545 y τ ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (w033771 hy _ (τ.injective.comp Sum.inl_injective) i))
    (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 (w033771 hy _ (τ.injective.comp Sum.inr_injective) i))

theorem w659222 (v : AbsoluteValue K ℝ) (f : Fin r → Fin (m + 3)) (hf : Function.Injective f) :
    log (v (∏ i, ∏ j ∈ Ioi i, (y (f j) - y (f i)))) = ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) := by
  rw [map_prod, log_prod fun i _ => v.ne_zero (prod_ne_zero_iff.2 (w033771 hy f hf i))]
  refine sum_congr rfl fun i _ => ?_
  rw [map_prod, log_prod fun j hj => v.ne_zero (w033771 hy f hf i j hj)]

theorem w023324 (v : AbsoluteValue K ℝ) {D : Fin (m + 3) → Fin (m + 3) → ℝ} {μ : Fin (m + 3) → ℝ}
    (hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j)) (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) :
    w174429 τ D = log (v (w929441 y τ)) + ∑ i, μ i ∧ w189407 τ D = log (v (w049545 y τ)) + (r - 1) * ∑ i, μ i := by
  have hl := τ.injective.comp Sum.inl_injective
  have hr := τ.injective.comp Sum.inr_injective
  have row : ∀ f : Fin r → Fin (m + 3), Function.Injective f → ∑ i, ∑ j ∈ Ioi i, D (f j) (f i) =
      ∑ i, ∑ j ∈ Ioi i, log (v (y (f j) - y (f i))) + ∑ i, ∑ j ∈ Ioi i, (μ (f j) + μ (f i)) := fun f hf => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => hD _ _ (hf.ne (mem_Ioi.1 hj).ne')
  constructor
  · rw [← w052545 τ, w929441, map_prod, log_prod fun k _ => v.ne_zero (w591700 hy τ k), w174429, w174429,
      ← sum_add_distrib]
    exact sum_congr rfl fun k _ => hD _ _ (τ.injective.ne Sum.inl_ne_inr)
  · have h := w576385 hy τ
    rw [w049545] at h
    rw [← w643826 τ, w049545, map_mul, log_mul (v.ne_zero (left_ne_zero_of_mul h)) (v.ne_zero (right_ne_zero_of_mul h)),
      w659222 hy v (fun k => τ (.inl k)) hl, w659222 hy v (fun k => τ (.inr k)) hr, w189407, w189407,
      row (fun k => τ (.inl k)) hl, row (fun k => τ (.inr k)) hr]
    ring

theorem w898219 (hr : 5 ≤ r) (τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (v : AbsoluteValue K ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (w573381 : ∀ a b, v (a + b) ≤ exp κ * max (v a) (v b)) :
    ∃ (p : Fin m → Fin (m + 3)) (τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)), (∀ k, p k ≠ 0 ∧ p k < v456095 k) ∧
      ∀ (τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (c : ℝ),
        (c ≤ 0 ∨ ∃ k, c ≤ |log (v (v629579 y (v456095 k) - v629579 y (p k)))|) →
        (r - 1) * (log (v (w929441 y τ)) + ∑ k, log (v (v629579 y (v456095 k) - v629579 y (p k))) + c) ≤
          3 * log (v (w049545 y τ₀)) + (r - 1) * log (v (v668546 y)) + 32 * r ^ 4 * κ := by
  classical
  set L : Fin (m + 3) → Fin (m + 3) → ℝ := fun i j => log (v (v629579 y i - v629579 y j)) with hL
  obtain ⟨Λ₀, w833291⟩ := Finite.exists_le fun q : Fin (m + 3) × Fin (m + 3) => |L q.1 q.2|
  obtain ⟨Λ, w437587, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ∀ i j, -Λ < L i j ∧ L i j < Λ :=
    ⟨Λ₀ + 1, by linarith [w833291 (0, 0), abs_nonneg (L 0 0)], fun i j => abs_lt.1 (by linarith [w833291 (i, j)])⟩
  obtain ⟨D, hD0, hD1, w750152⟩ : ∃ D : Fin (m + 3) → Fin (m + 3) → ℝ, (∀ i, D i i = -Λ) ∧
      (∀ i j, i ≠ j → i = 0 ∨ j = 0 → D i j = Λ) ∧ ∀ i j, i ≠ j → i ≠ 0 → j ≠ 0 → D i j = L i j :=
    ⟨fun i j => if i = j then -Λ else if i = 0 ∨ j = 0 then Λ else L i j, fun i => if_pos rfl,
      fun i j h h' => (if_neg h).trans (if_pos h'), fun i j h h1 h2 => (if_neg h).trans (if_neg (by tauto))⟩
  have hb : ∀ i j, -Λ ≤ D i j ∧ D i j ≤ Λ := fun i j => by
    by_cases h : i = j
    · rw [h, hD0]; constructor <;> linarith
    · by_cases h' : i = 0 ∨ j = 0
      · rw [hD1 i j h h']; constructor <;> linarith
      · rw [w750152 i j h (by tauto) (by tauto)]; exact ⟨(hΛ i j).1.le, (hΛ i j).2.le⟩
  set μ : Fin (m + 3) → ℝ := fun i =>
    if i = 0 then Λ - log (v (v563462 y)) / 2 else log (v (v563462 y)) / 2 - log (v (y i - y 0)) with hμ
  have hD : ∀ i j, i ≠ j → D i j = log (v (y i - y j)) + (μ i + μ j) := fun i j h => by
    by_cases hi : i = 0
    · rw [hD1 i j h (.inl hi)]
      subst hi
      simp only [hμ, if_neg h.symm, if_true, v.map_sub (y 0)]
      ring
    · by_cases hj : j = 0
      · rw [hD1 i j h (.inr hj)]
        subst hj
        simp only [hμ, if_neg hi, if_true]
        ring
      · have h1 := v.ne_zero (w623501 hy)
        have h2 := v.ne_zero (w988767 hy h)
        have h3 := v.ne_zero (w988767 hy hi)
        have h4 := v.ne_zero (w988767 hy hj)
        rw [w750152 i j h hi hj]
        simp only [hL, hμ, if_neg hi, if_neg hj]
        rw [w454022 hy hi hj, map_div₀, map_mul, map_mul, log_div (mul_ne_zero h1 h2) (mul_ne_zero h3 h4),
          log_mul h1 h2, log_mul h3 h4]
        ring
  have symm : ∀ i j, D i j = D j i := fun i j => by
    by_cases h : i = j
    · rw [h]
    · rw [hD i j h, hD j i (Ne.symm h), v.map_sub, add_comm (μ i)]
  have w664113 : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ := fun i j k => by
    have m1 := le_max_left (D i j) (D j k)
    have w066881 := le_max_right (D i j) (D j k)
    by_cases hik : i = k
    · rw [show D i k = -Λ by rw [hik, hD0]]; linarith [(hb i j).1]
    by_cases hij : i = j
    · rw [show D i k = D j k by rw [hij]]; linarith
    by_cases hjk : j = k
    · rw [show D i k = D i j by rw [hjk]]; linarith
    by_cases h0 : i = 0 ∨ j = 0
    · linarith [hD1 i j hij h0, (hb i k).2]
    by_cases hk : k = 0
    · linarith [hD1 j k hjk (.inr hk), (hb i k).2]
    obtain ⟨hi, hj⟩ := not_or.1 h0
    have p1 := v.pos (w415905 hy hi hj hij)
    have p2 := v.pos (w415905 hy hj hk hjk)
    have h := log_le_log (v.pos (w415905 hy hi hk hik))
      (sub_add_sub_cancel (v629579 y i) (v629579 y j) (v629579 y k) ▸ w573381 (v629579 y i - v629579 y j) (v629579 y j - v629579 y k))
    rw [log_mul (exp_ne_zero _) (lt_max_of_lt_left p1).ne', log_exp] at h
    have e1 := w750152 i j hij hi hj
    have e2 := w750152 j k hjk hj hk
    rw [w750152 i k hik hi hk]
    simp only [hL] at e1 e2 ⊢
    rcases max_choice (v (v629579 y i - v629579 y j)) (v (v629579 y j - v629579 y k)) with h' | h' <;> rw [h'] at h <;> linarith
  have : Nonempty (Fin r ⊕ Fin r ≃ Fin (m + 3)) := ⟨τ₁⟩
  obtain ⟨τ₀, w159613⟩ := Finite.exists_min fun τ : Fin r ⊕ Fin r ≃ Fin (m + 3) => w174429 τ D
  choose q hq w305471 using fun k : Fin (m + 2) =>
    exists_min_image (Iio k.succ) (D k.succ) ⟨0, mem_Iio.2 k.succ_pos⟩
  simp only [mem_Iio] at hq w305471
  have w190203 : ∀ k : Fin (m + 2), 1 < k.succ → q k ≠ 0 := fun k hk h => by
    have := w305471 k 1 hk
    rw [h, hD1 _ _ k.succ_ne_zero (.inr rfl), w750152 _ _ hk.ne' k.succ_ne_zero w982421] at this
    linarith [(hΛ k.succ 1).2]
  have hp : ∀ k : Fin m, q k.succ.succ ≠ 0 ∧ q k.succ.succ < v456095 k := fun k => ⟨w190203 _ (w375238 k), hq _⟩
  have w559697 : ∀ k : Fin m, D (v456095 k) (q k.succ.succ) = L (v456095 k) (q k.succ.succ) := fun k =>
    w750152 _ _ (hp k).2.ne' (Fin.succ_ne_zero _) (hp k).1
  have h21 : D 2 1 = 0 := by
    rw [w750152 _ _ w953974 w899478 w982421]
    simp only [hL, w853799 hy, w014733, sub_zero, map_one, log_one]
  have w754179 : D 1 0 = Λ := hD1 _ _ w982421 (.inr rfl)
  have w177297 : ∑ k : Fin (m + 2), D k.succ (q k) = Λ + ∑ k, L (v456095 k) (q k.succ.succ) := by
    have e0 : q 0 = 0 := by
      have := Fin.lt_def.1 (hq 0)
      exact Fin.ext (by simpa using this)
    have e1 : q (Fin.succ 0) = 1 := by
      have h1 := Fin.lt_def.1 (hq (Fin.succ 0))
      have h2 := Fin.val_ne_of_ne (w190203 (Fin.succ 0) (Fin.lt_def.2 (by
        simp only [Fin.val_succ, Fin.val_zero, Fin.val_one]; omega)))
      refine Fin.ext ?_
      simp only [Fin.val_succ, Fin.val_zero, Fin.val_one] at h1 h2 ⊢
      omega
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, e0, e1, ← sum_congr rfl fun k _ => w559697 k]
    change D 1 0 + (D 2 1 + ∑ k, D (v456095 k) (q k.succ.succ)) = _
    rw [w754179, h21, zero_add]
  have hw : log (v (v668546 y)) = 2 * ∑ i, μ i - 2 * Λ := by
    have h1 := v.ne_zero (w623501 hy)
    have h2 : ∀ k ∈ (univ : Finset (Fin (m + 2))), v (y k.succ - y 0) ≠ 0 := fun k _ =>
      v.ne_zero (w988767 hy k.succ_ne_zero)
    rw [v668546, map_div₀, map_pow, map_pow, map_prod,
      log_div (pow_ne_zero _ h1) (pow_ne_zero _ (prod_ne_zero_iff.2 h2)), log_pow, log_pow, log_prod h2,
      Fin.sum_univ_succ μ]
    simp only [hμ, if_true, if_neg (Fin.succ_ne_zero _), sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  refine ⟨fun k => q k.succ.succ, τ₀, hp, fun τ c hc => ?_⟩
  obtain ⟨hi, lo, hlo, hhi, hc⟩ : ∃ hi lo : Fin (m + 3) × Fin (m + 3), lo.1 ≠ lo.2 ∧ (hi.1 ≠ 0 ∧ hi.2 ≠ 0) ∧
      c ≤ D hi.1 hi.2 - D lo.1 lo.2 := by
    rcases hc with hc | ⟨k, hc⟩
    · exact ⟨(2, 1), (2, 1), w953974, ⟨w899478, w982421⟩, by rwa [sub_self]⟩
    · rcases le_abs.1 hc with hc | hc
      · exact ⟨(v456095 k, q k.succ.succ), (2, 1), w953974, ⟨Fin.succ_ne_zero k.succ.succ, (hp k).1⟩, by
          rwa [h21, w559697, sub_zero]⟩
      · exact ⟨(2, 1), (v456095 k, q k.succ.succ), (hp k).2.ne', ⟨w899478, w982421⟩, by
          rwa [h21, w559697, zero_sub]⟩
  have main := w866205 hr τ₀ τ q hi lo D hκ symm (fun i j k => by rw [hD0]; exact (hb j k).1) (fun i j => (hb i j).2)
    (fun j hj => hD1 _ _ (Ne.symm hj) (.inl rfl)) w664113 w159613 w305471 hlo hhi
  rw [w625403, (w023324 hy v hD τ).1, (w023324 hy v hD τ₀).2, w177297, w754179] at main
  have h5 : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ r - 1 by linarith)
  rw [hw]
  simp only [hL] at main
  linarith

end w018216.w052580

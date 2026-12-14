module

public import P.M68397

@[expose] public section

open scoped BigOperators
noncomputable section

namespace w357961.w075803.w700974

theorem w969331 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have low : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have high : ρ - 1 ≤ ρ * Real.log ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at this
  induction K with
  | zero => simp
  | succ K ih =>
    have pos : 0 ≤ a * ρ ^ K := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith [ih.1, mul_le_mul_of_nonneg_left low pos]
    · linarith [ih.2, mul_le_mul_of_nonneg_left high pos]

def v455516 (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def v655071 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / w080701.v489123 η⌋₊
def v903378 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * v455516 η ^ k / (1 - η / 4)
def w757148 (θ η L : ℝ) : Finset ℝ := (Finset.range (v655071 θ η)).image (v903378 θ η L)

variable {θ η L : ℝ}

theorem w411127 (hη : 0 < η) (w018422 : η < 1 / 4) : 1 < v455516 η ∧ v455516 η ≤ 1 + η ∧ η / 2 ≤ w080701.v489123 η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith

theorem w827387 (w018422 : η < 1 / 4) (k : ℕ) : w080701.lo η (v903378 θ η L k) = θ * L * v455516 η ^ k :=
  div_mul_cancel₀ _ (by linarith)

theorem w939766 (k : ℕ) : w080701.v579514 η (v903378 θ η L k) = θ * L * v455516 η ^ (k + 1) := by
  rw [w080701.v579514, v903378, pow_succ, ← mul_assoc, v455516]
  ring

theorem w894727 (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (w018422 : η < 1 / 4) (hL : 0 < L) :
    StrictMono (v903378 θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (w411127 hη w018422).1 h)
    (mul_pos (by linarith) hL)) (by linarith)

theorem w406465 (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (w018422 : η < 1 / 4) :
    θ * v455516 η ^ v655071 θ η ≤ 1 ∧ 1 - η ≤ θ * v455516 η ^ v655071 θ η ∧ (v655071 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, w⟩ := w411127 hη w018422
  have hθ : 0 < θ := by linarith
  have hw : 0 < w080701.v489123 η := by linarith
  have w328917 : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have w213939 : Real.log θ⁻¹ ≤ 1 := by
    have : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below : (v655071 θ η : ℝ) ≤ Real.log θ⁻¹ / w080701.v489123 η := Nat.floor_le (div_nonneg w328917 hw.le)
  have above : Real.log θ⁻¹ / w080701.v489123 η < (v655071 θ η + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power : ∀ k : ℕ, Real.log (v455516 η ^ k) = k * w080701.v489123 η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last : θ * v455516 η ^ v655071 θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos : 0 < θ * v455516 η ^ v655071 θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (v655071 θ η))]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (w018422 : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη w018422 hL

theorem w193655 : ∀ l ∈ w757148 θ η L, L / 2 ≤ l ∧ w080701.v579514 η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (w411127 hη w018422).1.le
  have pos : 0 < θ * L := mul_pos (by linarith) hL
  constructor
  · rw [v903378, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [w939766]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k + 1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (w406465 h0 h1 hη w018422).1 hL.le]

omit h1 in
theorem w238431 : ∀ l ∈ w757148 θ η L, ∀ l' ∈ w757148 θ η L, l < l' → w080701.v579514 η l ≤ w080701.lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [w939766, w827387 w018422]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (w411127 hη w018422).1.le
    ((w894727 h0 hη w018422 hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le

omit hL in
theorem w637915 : ((w757148 θ η L).card : ℝ) ≤ 2 / η := by
  refine le_trans ?_ (w406465 h0 h1 hη w018422).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

omit h1 in
theorem w630883 (f : ℝ → ℝ) :
    ∑ l ∈ w757148 θ η L, f (w080701.lo η l) = ∑ k ∈ Finset.range (v655071 θ η), f (θ * L * v455516 η ^ k) := by
  rw [w757148, Finset.sum_image (w894727 h0 hη w018422 hL).injective.injOn]
  simp only [w827387 w018422]

theorem w212542 : |∑ l ∈ w757148 θ η L, w080701.lo η l * w080701.v489123 η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, w⟩ := w411127 hη w018422
  obtain ⟨c₁, c₂, -⟩ := w406465 h0 h1 hη w018422
  obtain ⟨s₁, s₂⟩ := w969331 (mul_pos (by linarith : 0 < θ) hL).le (one_pos.trans r₁) (v655071 θ η)
  rw [w630883 h0 hη w018422 hL (· * w080701.v489123 η)]
  change |∑ k ∈ _, _ * Real.log (v455516 η) - _| ≤ _
  set S := ∑ k ∈ Finset.range (v655071 θ η), θ * L * v455516 η ^ k * Real.log (v455516 η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have w451989 : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith

theorem w608784 :
    |∑ l ∈ w757148 θ η L, w080701.lo η l ^ 2 * w080701.v489123 η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := w411127 hη w018422
  obtain ⟨c₁, c₂, -⟩ := w406465 h0 h1 hη w018422
  obtain ⟨s₁, s₂⟩ := w969331 (sq_nonneg (θ * L)) (pow_pos (one_pos.trans r₁) 2) (v655071 θ η)
  rw [w630883 h0 hη w018422 hL (· ^ 2 * w080701.v489123 η)]
  set S := ∑ k ∈ Finset.range (v655071 θ η), (θ * L * v455516 η ^ k) ^ 2 * w080701.v489123 η
  have w922021 : ∑ k ∈ Finset.range (v655071 θ η), (θ * L) ^ 2 * (v455516 η ^ 2) ^ k * Real.log (v455516 η ^ 2) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2 * (_ * Real.log (v455516 η))
    push_cast
    ring
  have last : (θ * L) ^ 2 * (v455516 η ^ 2) ^ v655071 θ η = (θ * v455516 η ^ v655071 θ η) ^ 2 * L ^ 2 := by
    rw [pow_right_comm]
    ring
  rw [w922021, last] at s₁ s₂
  set u := θ * v455516 η ^ v655071 θ η
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁ : u ^ 2 * L ^ 2 ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂ : (1 - 2 * η) * L ^ 2 ≤ u ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃ : v455516 η ^ 2 * (2 * S) ≤ (1 + 3 * η) * (2 * S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have w451989 : η * (2 * S) ≤ η * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ * L)]) hη.le
  have w742736 : 0 ≤ η * L ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end w357961.w075803.w700974

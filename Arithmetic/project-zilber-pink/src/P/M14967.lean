module

public import P.M89851

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators
noncomputable section

namespace w357961.w534253.w357961.w075803.w700974
open _root_.w357961

theorem w969331 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have hl : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have hu : ρ - 1 ≤ ρ * Real.log ρ := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le, mul_inv_cancel₀ hρ.ne']
  induction K with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ a * ρ ^ n := mul_nonneg ha (pow_nonneg hρ.le n)
    simp only [Finset.sum_range_succ, show a * ρ ^ (n + 1) = a * ρ ^ n * ρ by ring]
    exact ⟨by linarith [ih.1, mul_le_mul_of_nonneg_left hl hp], by linarith [ih.2, mul_le_mul_of_nonneg_left hu hp]⟩

def v455516 (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def v655071 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / w080701.v489123 η⌋₊
def v903378 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * v455516 η ^ k / (1 - η / 4)
def w757148 (θ η L : ℝ) : Finset ℝ := (Finset.range (v655071 θ η)).image (v903378 θ η L)

variable {θ η L : ℝ}

theorem w411127 (hη : 0 < η) (w018422 : η < 1 / 4) : 1 < v455516 η ∧ v455516 η ≤ 1 + η ∧ η / 2 ≤ w080701.v489123 η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have r₁ : 1 < v455516 η := by rw [v455516, lt_div_iff₀ hd]; linarith
  have r₃ : (v455516 η)⁻¹ ≤ 1 - η / 2 := by rw [v455516, inv_div, div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨r₁, by rw [v455516, div_le_iff₀ hd]; nlinarith, (show η / 2 ≤ 1 - (v455516 η)⁻¹ by linarith).trans (Real.one_sub_inv_le_log_of_pos (by linarith : 0 < v455516 η))⟩

theorem w827387 (w018422 : η < 1 / 4) (k : ℕ) : w080701.lo η (v903378 θ η L k) = θ * L * v455516 η ^ k := by
  unfold w080701.lo v903378; exact div_mul_cancel₀ _ (ne_of_gt (by linarith))

theorem w939766 (k : ℕ) : w080701.v579514 η (v903378 θ η L k) = θ * L * v455516 η ^ (k + 1) := by
  rw [w080701.v579514, v903378, pow_succ]
  generalize v455516 η ^ k = p; rw [v455516]; ring

theorem w894727 (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (w018422 : η < 1 / 4) (hL : 0 < L) :
    StrictMono (v903378 θ η L) := by
  intro a b hab
  unfold v903378
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (w411127 hη w018422).1 hab)
    (mul_pos (by linarith) hL)) (by linarith)

theorem w406465 (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (w018422 : η < 1 / 4) :
    θ * v455516 η ^ v655071 θ η ≤ 1 ∧ 1 - η ≤ θ * v455516 η ^ v655071 θ η ∧ (v655071 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, hw₂⟩ := w411127 hη w018422
  have hθ : 0 < θ := by linarith
  have hρ : 0 < v455516 η := by linarith
  have wpos : 0 < w080701.v489123 η := by linarith
  have inv : Real.log θ⁻¹ = -Real.log θ := Real.log_inv θ
  have two : θ⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hθ]; linarith
  have fl : (v655071 θ η : ℝ) * w080701.v489123 η ≤ Real.log θ⁻¹ := (le_div_iff₀ wpos).1 (Nat.floor_le (div_nonneg (by rw [inv]; linarith [Real.log_neg hθ h1]) wpos.le))
  have w338389 : Real.log θ⁻¹ < ((v655071 θ η : ℝ) + 1) * w080701.v489123 η := (div_lt_iff₀ wpos).1 (Nat.lt_floor_add_one _)
  have w553964 : ∀ k : ℕ, Real.log (θ * v455516 η ^ k) = Real.log θ + k * w080701.v489123 η := fun k => by rw [show w080701.v489123 η = Real.log (v455516 η) from rfl, Real.log_mul hθ.ne' (pow_pos hρ k).ne', Real.log_pow]
  have hpos : 0 < θ * v455516 η ^ v655071 θ η := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.log_le_iff_le_exp hpos).1 (show Real.log (θ * v455516 η ^ v655071 θ η) ≤ 0 by rw [w553964]; linarith)
    rwa [Real.exp_zero] at h
  · have h : 0 < Real.log (θ * v455516 η ^ (v655071 θ η + 1)) := by rw [w553964]; push_cast; linarith
    have h' := (Real.lt_log_iff_exp_lt (by positivity)).1 h
    rw [Real.exp_zero, pow_succ, ← mul_assoc] at h'
    have e : 1 < θ * v455516 η ^ v655071 θ η * (1 + η) := by linarith [mul_le_mul_of_nonneg_left r₂ hpos.le]
    nlinarith [mul_pos (sub_pos.2 e) (show (0 : ℝ) < 1 - η by linarith), mul_nonneg hpos.le (sq_nonneg η)]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg (α := ℝ) (v655071 θ η)), Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (w018422 : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη w018422 hL

theorem w193655 : ∀ l ∈ w757148 θ η L, L / 2 ≤ l ∧ w080701.v579514 η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨r₁, -, -⟩ := w411127 hη w018422
  have w257143 : 0 < θ * L := mul_pos (by linarith) hL
  have mono : v455516 η ^ (k + 1) ≤ v455516 η ^ v655071 θ η := pow_le_pow_right₀ r₁.le (Finset.mem_range.1 hk)
  refine ⟨?_, ?_⟩
  · rw [v903378, le_div_iff₀ (by linarith)]
    nlinarith [le_mul_of_one_le_right w257143.le (one_le_pow₀ r₁.le (n := k)), mul_le_mul_of_nonneg_right h0 hL.le, mul_pos hL hη]
  · rw [w939766]
    nlinarith [mul_le_mul_of_nonneg_left mono w257143.le, mul_le_mul_of_nonneg_left (w406465 h0 h1 hη w018422).1 hL.le]

omit h1 in
theorem w238431 : ∀ l ∈ w757148 θ η L, ∀ l' ∈ w757148 θ η L, l < l' → w080701.v579514 η l ≤ w080701.lo η l' := by
  intro l hl l' hl' hlt
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  have step : v455516 η ^ (k + 1) ≤ v455516 η ^ k' :=
    pow_le_pow_right₀ (w411127 hη w018422).1.le ((w894727 h0 hη w018422 hL).lt_iff_lt.1 hlt)
  rw [w939766, w827387 w018422]
  exact mul_le_mul_of_nonneg_left step (mul_pos (by linarith) hL).le

omit hL in
theorem w637915 : ((w757148 θ η L).card : ℝ) ≤ 2 / η := by
  have hc : (w757148 θ η L).card ≤ v655071 θ η := Finset.card_image_le.trans (Finset.card_range _).le
  exact le_trans (by exact_mod_cast hc) (w406465 h0 h1 hη w018422).2.2

omit h1 in
theorem w630883 (f : ℝ → ℝ) :
    ∑ l ∈ w757148 θ η L, f (w080701.lo η l) = ∑ k ∈ Finset.range (v655071 θ η), f (θ * L * v455516 η ^ k) := by
  unfold w757148
  rw [Finset.sum_image (Set.injOn_of_injective (w894727 h0 hη w018422 hL).injective)]
  exact Finset.sum_congr rfl fun k _ => by rw [w827387 w018422]

theorem w212542 : |∑ l ∈ w757148 θ η L, w080701.lo η l * w080701.v489123 η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, -⟩ := w411127 hη w018422
  obtain ⟨u₁, w188269, -⟩ := w406465 h0 h1 hη w018422
  have w257143 : 0 ≤ θ * L := (mul_pos (by linarith) hL).le
  rw [w630883 h0 hη w018422 hL (· * w080701.v489123 η)]
  change |∑ k ∈ Finset.range (v655071 θ η), θ * L * v455516 η ^ k * Real.log (v455516 η) - (1 - θ) * L| ≤ 3 * η * L
  obtain ⟨g₁, g₂⟩ := w969331 w257143 (by linarith : 0 < v455516 η) (v655071 θ η)
  set S := ∑ k ∈ Finset.range (v655071 θ η), θ * L * v455516 η ^ k * Real.log (v455516 η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg w257143 (pow_nonneg (by linarith) k)) (Real.log_nonneg r₁.le)
  have a₄ : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right u₁ hL.le]) hη.le
  rw [abs_le]
  constructor <;> linarith [mul_pos hη hL, mul_le_mul_of_nonneg_right u₁ hL.le, mul_le_mul_of_nonneg_right w188269 hL.le, mul_le_mul_of_nonneg_right r₂ S₀]

theorem w608784 :
    |∑ l ∈ w757148 θ η L, w080701.lo η l ^ 2 * w080701.v489123 η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := w411127 hη w018422
  obtain ⟨u₁, w188269, -⟩ := w406465 h0 h1 hη w018422
  rw [w630883 h0 hη w018422 hL (· ^ 2 * w080701.v489123 η)]
  obtain ⟨g₁, g₂⟩ := w969331 (sq_nonneg (θ * L)) (pow_pos (by linarith : 0 < v455516 η) 2) (v655071 θ η)
  have two : ∑ k ∈ Finset.range (v655071 θ η), (θ * L) ^ 2 * (v455516 η ^ 2) ^ k * Real.log (v455516 η ^ 2) =
      2 * ∑ k ∈ Finset.range (v655071 θ η), (θ * L * v455516 η ^ k) ^ 2 * w080701.v489123 η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, show w080701.v489123 η = Real.log (v455516 η) from rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    push_cast; ring
  have e : (θ * L) ^ 2 * (v455516 η ^ 2) ^ v655071 θ η = (θ * v455516 η ^ v655071 θ η) ^ 2 * L ^ 2 := by rw [← pow_mul, mul_comm 2 (v655071 θ η), pow_mul]; ring
  rw [two, e] at g₁ g₂
  set T := ∑ k ∈ Finset.range (v655071 θ η), (θ * L * v455516 η ^ k) ^ 2 * w080701.v489123 η
  set u := θ * v455516 η ^ v655071 θ η
  have T₀ : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have q₁ : u ^ 2 ≤ 1 := by nlinarith
  have q₂ : 1 - 2 * η ≤ u ^ 2 := by nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 - η) w188269]
  have q₃ : v455516 η ^ 2 ≤ 1 + 3 * η := by nlinarith [mul_le_mul r₂ r₂ (by linarith : (0 : ℝ) ≤ v455516 η) (by linarith)]
  have T₁ : T ≤ L ^ 2 / 2 := by linarith [sq_nonneg (θ * L), mul_le_mul_of_nonneg_right q₁ (sq_nonneg L)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (θ * L), mul_pos hη (pow_pos hL 2), mul_le_mul_of_nonneg_left T₁ hη.le, mul_le_mul_of_nonneg_right q₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right q₂ (sq_nonneg L), mul_le_mul_of_nonneg_right q₃ (by linarith : (0 : ℝ) ≤ 2 * T)]

end w357961.w534253.w357961.w075803.w700974

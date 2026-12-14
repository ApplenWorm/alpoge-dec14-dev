module

public import P.M97925

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w279984.w478601

open w920300 w920300.v493898

private theorem w289936 (T : ℤ) :
    Finset.Ico (0 : ℤ) T = (Finset.range T.toNat).image fun i : ℕ => (i : ℤ) := by
  ext k
  simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨k.toNat, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

theorem w305351 (η : ℝ) (T : ℤ) (hT : 0 ≤ T) :
    ∑ k ∈ Finset.Ico (0 : ℤ) T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) = Real.exp (T * η) - 1 := by
  rw [w289936, Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
  have := Finset.sum_range_sub (fun i : ℕ => Real.exp ((i : ℝ) * η)) T.toNat
  have hT' : ((T.toNat : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hT
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, Real.exp_zero, hT'] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring_nf

theorem w529849 {η : ℝ} (hη : 0 ≤ η) {k : ℤ} (hk : 0 ≤ k) :
    η ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) := by
  have h1 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 1 ≤ Real.exp (k * η) := Real.one_le_exp (mul_nonneg (by exact_mod_cast hk) hη)
  have h3 : η + 1 ≤ Real.exp η := Real.add_one_le_exp η
  rw [h1]
  nlinarith

theorem w915230 (g : ℤ → ℕ) (η : ℝ) {m : ℕ} (hg : ∀ k, g k ≤ m) (k₀ k₁ : ℤ) :
    w189047.wt (w189047.w225257 g) η m k₀ k₁ =
      ∑ k ∈ Finset.Ico k₀ k₁, (g k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  unfold w189047.wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  unfold w189047.w225257
  simp only [apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_one, NNReal.coe_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range m).filter (fun j => j < g k) = Finset.range (g k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := hg k; omega
  rw [this, Finset.card_range]

theorem w480029 {g₁ g₂ : ℤ → ℕ} (h12 : ∀ k, g₁ k ≤ g₂ k) {η : ℝ} (hη : 0 ≤ η) (m : ℕ)
    (k₀ k₁ : ℤ) : w189047.wt (w189047.w225257 g₁) η m k₀ k₁ ≤ w189047.wt (w189047.w225257 g₂) η m k₀ k₁ := by
  unfold w189047.wt
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  unfold w189047.w225257
  have := h12 k
  split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

theorem w032996 (η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) :
    w189047.wt (w189047.w225257 fun _ => 0) η m k₀ k₁ = 0 := by
  unfold w189047.wt w189047.w225257
  simp

private theorem w183810 {η : ℝ} (hη : 0 < η) (k : ℤ) :
    1 * Real.exp (k * η) < Real.exp ((k + 1) * η) ∧ Real.exp ((k + 1) * η) ≤ 1 * Real.exp ((k + 1) * η) := by
  rw [one_mul, one_mul]
  exact ⟨Real.exp_lt_exp.mpr (by linarith), le_rfl⟩

theorem w185707 (g : ℤ → ℕ) {η : ℝ} (hη : 0 < η) (m : ℕ) (k : ℤ) :
    w538708 (w189047.w321324 (w189047.w225257 g) 1 η) 1 η m k ≤ g k := by
  classical
  unfold w538708
  refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_range (g k)).le
  rw [Finset.mem_filter] at hj
  have h1 := hj.2 _ (w183810 hη k).1 (w183810 hη k).2
  have hc : ⌈Real.log (Real.exp ((k + 1) * η) / 1) / η⌉ - 1 = k := by
    rw [div_one, Real.log_exp, mul_div_assoc, div_self hη.ne', mul_one]
    have : ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [this, Int.ceil_intCast]; ring
  unfold w189047.w321324 at h1
  rw [if_pos (Real.exp_pos _), hc] at h1
  unfold w189047.w225257 at h1
  rw [Finset.mem_range]
  by_contra hlt
  rw [if_neg hlt] at h1
  exact zero_ne_one h1

theorem w194060 {η : ℝ} (hη : 0 < η) (m : ℕ) (k : ℤ) :
    w538708 (0 : ℕ → ℝ → ℝ≥0) 1 η m k = 0 := by
  classical
  unfold w538708
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  have := hj _ (w183810 hη k).1 (w183810 hη k).2
  simp at this

end w920300.v493898.w279984.w478601

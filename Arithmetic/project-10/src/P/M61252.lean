module
public import P.M40494

@[expose] public section

namespace w387988.w304991

private lemma w179300 {A : ℤ} {Z : ℝ} {k : ℕ} (hk : k ≠ 0)
    (h : ((A.natAbs ^ k : ℕ) : ℝ) ≤ Z) : A.natAbs ≤ ⌊Z ^ (k⁻¹ : ℝ)⌋₊ := by
  apply Nat.le_floor
  push_cast at h
  calc (A.natAbs : ℝ) = ((A.natAbs : ℝ) ^ k) ^ (k⁻¹ : ℝ) :=
        (Real.pow_rpow_inv_natCast (by positivity) hk).symm
    _ ≤ Z ^ (k⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) h (by positivity)

private lemma w855825 (n : ℕ) : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
  rw [Int.card_Icc]
  omega

private lemma w120837 {x : ℝ} (hx : 1 ≤ x) : (2 * ⌊x⌋₊ + 1 : ℝ) ≤ 3 * x := by
  have := Nat.floor_le (zero_le_one.trans hx)
  linarith

theorem w430922 : w844452 := by
  intro Z w512847 S hS
  have hsub : S ⊆ Finset.Icc (-(⌊Z ^ (3⁻¹ : ℝ)⌋₊ : ℤ)) ⌊Z ^ (3⁻¹ : ℝ)⌋₊ ×ˢ
      Finset.Icc (-(⌊Z ^ (2⁻¹ : ℝ)⌋₊ : ℤ)) ⌊Z ^ (2⁻¹ : ℝ)⌋₊ := by
    intro q hq
    have h := hS q hq
    rw [w326043, Nat.cast_max, max_le_iff] at h
    have hA := w179300 (by norm_num) h.1
    have hB := w179300 (by norm_num) h.2
    push_cast at hA hB
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have w019127 : 0 < Z := zero_lt_one.trans_le w512847
  have hcard : (S.card : ℝ) ≤ (2 * ⌊Z ^ (3⁻¹ : ℝ)⌋₊ + 1) * (2 * ⌊Z ^ (2⁻¹ : ℝ)⌋₊ + 1) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_product, w855825, w855825] at this
    exact_mod_cast this
  calc (S.card : ℝ) ≤ (3 * Z ^ (3⁻¹ : ℝ)) * (3 * Z ^ (2⁻¹ : ℝ)) :=
        hcard.trans (mul_le_mul (w120837 (Real.one_le_rpow w512847 (by norm_num)))
          (w120837 (Real.one_le_rpow w512847 (by norm_num))) (by positivity)
          (by positivity))
    _ = 9 * Z ^ ((5 : ℝ) / 6) := by
      rw [show (5 : ℝ) / 6 = 3⁻¹ + 2⁻¹ by norm_num, Real.rpow_add w019127]
      ring

end w387988.w304991

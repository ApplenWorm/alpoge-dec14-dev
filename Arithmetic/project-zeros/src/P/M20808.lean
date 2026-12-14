module

public import P.M66060

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w920300.v493898.w827452.w593166

theorem w593094 {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (w047857.w846005 r s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
  · simp [w047857.w846005]
  · intro i l hli
    simp [w047857.w846005, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

theorem w810754 {R : Type*} [CommRing R] (r : ℕ) (v : ℤ) :
    (w047857.w846005 r v).map (Int.cast : ℤ → R) = w047857.w846005 r (v : R) := by
  ext i l
  simp [w047857.w846005]

theorem w982610 {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (w047857.w786356 (r := r) s) := by
  have hs : Function.Surjective (w047857.w846005 r s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (w593094 r s)
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem w081493 (r : ℕ) {v : ℤ} (w573381 : 1 ≤ v ∧ v ≤ 3) (i l : Fin (r + 1)) :
    |w047857.w846005 r v i l| ≤ 4 ^ r := by
  simp only [w047857.w846005]
  rw [abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (by omega : (0 : ℤ) < v)]
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.1 l.2
  by_cases w425870 : (i : ℕ) ≤ l
  · have hsum : (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) ≤ 4 ^ (l : ℕ) := by
      have h := add_pow (1 : ℤ) 3 (l : ℕ)
      norm_num at h
      rw [h]
      have := Finset.single_le_sum (f := fun m => 3 ^ ((l : ℕ) - m) * (((l : ℕ).choose m : ℕ) : ℤ))
        (s := Finset.range ((l : ℕ) + 1)) (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le w425870))
      simpa [mul_comm] using this
    calc (((l : ℕ).choose i : ℕ) : ℤ) * v ^ ((l : ℕ) - i) ≤ (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) := by
          gcongr
          all_goals omega
      _ ≤ 4 ^ (l : ℕ) := hsum
      _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem w985775 (r : ℕ) {v : ℤ} (w573381 : 1 ≤ v ∧ v ≤ 3) (i : Fin (r + 1)) :
    ∑ l, ((|w047857.w846005 r v i l| : ℤ) : ℝ) ≤ (r + 1) * 4 ^ r := by
  calc ∑ l, ((|w047857.w846005 r v i l| : ℤ) : ℝ) ≤ ∑ _l : Fin (r + 1), (4 : ℝ) ^ r :=
        Finset.sum_le_sum fun l _ => by exact_mod_cast w081493 r w573381 i l
    _ = (r + 1) * 4 ^ r := by simp

end w920300.v493898.w827452.w593166

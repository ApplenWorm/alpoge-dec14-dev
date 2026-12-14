import Mathlib

set_option autoImplicit false
namespace w675311.D.w438664

theorem w721243 {O R : Type} [CommRing O] [Ring R] [Algebra O R] (a μ : O) (B : R) (n : ℕ) :
    ∃ r : R, (a • 1 + μ • B) ^ (n + 1) = a ^ (n + 1) • 1 + ((n + 1 : ℕ) * a ^ n * μ) • B + μ ^ 2 • r := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, h⟩ := ih
    refine ⟨((n + 1 : ℕ) * a ^ n) • (B * B) + (a • r + μ • (r * B)), ?_⟩
    rw [pow_succ, h]
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
    module

theorem v044035 (N e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (A : Matrix (Fin N) (Fin N) L) (c : L) (he : O.valuation (e : L) = 1)
    (h : A ^ e = c • (1 : Matrix _ _ L)) (lt : ∀ i j, O.valuation ((A - 1) i j) < 1) : ∃ ζ : L, A = ζ • (1 : Matrix _ _ L) := by
  rcases N with _ | N
  · exact ⟨0, Subsingleton.elim _ _⟩
  rcases e with _ | e
  · simp at he
  obtain ⟨M, hM⟩ : ∃ M, M = A - A 0 0 • 1 := ⟨_, rfl⟩
  obtain ⟨⟨i, j⟩, -, w382937⟩ := Finset.exists_max_image Finset.univ (fun p : Fin (N + 1) × Fin (N + 1) => O.valuation (M p.1 p.2)) Finset.univ_nonempty
  replace w382937 := fun r s => w382937 (r, s) (Finset.mem_univ _)
  by_cases z : M i j = 0
  · exact ⟨A 0 0, sub_eq_zero.1 (hM.symm.trans (Matrix.ext fun r s => by simpa [z] using w382937 r s))⟩
  have a1 : O.valuation (A 0 0) = 1 := by simpa using O.valuation.map_one_add_of_lt (lt 0 0)
  have one : O.valuation ((1 : Matrix _ _ L) i j) ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  have m1 : O.valuation (M i j) < 1 := by
    rw [show M i j = (A - 1) i j - (A - 1) 0 0 * (1 : Matrix _ _ L) i j by simp [hM]; ring]
    exact O.valuation.map_sub_lt (lt i j) ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' one).trans_lt (lt 0 0)))
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (N + 1)) (Fin (N + 1)) O, ∀ r s, (B r s : L) = M r s / M i j :=
    ⟨fun r s => ⟨_, O.mem_of_valuation_le_one _ ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (w382937 r s) zero_le))⟩, fun _ _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : O, a = A 0 0 := ⟨⟨_, O.mem_of_valuation_le_one _ a1.le⟩, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : O, μ = M i j := ⟨⟨_, O.mem_of_valuation_le_one _ m1.le⟩, rfl⟩
  obtain ⟨r, q⟩ := w721243 a μ B e
  have o : ∀ r s, (((1 : Matrix _ _ O) r s : O) : L) = (1 : Matrix (Fin (N + 1)) _ L) r s := fun r s => by rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
  have eA : O.subtype.mapMatrix (a • 1 + μ • B) = A := Matrix.ext fun r s => by
    show (a : L) * ((1 : Matrix _ _ O) r s : O) + μ * B r s = _
    rw [o, hB, hμ, mul_div_cancel₀ _ z, ha, hM]
    exact add_sub_cancel _ _
  rw [← eA, ← map_pow, q] at h
  have k : ∀ s t, (a : L) ^ (e + 1) * (1 : Matrix (Fin (N + 1)) _ L) s t + (e + 1 : ℕ) * a ^ e * μ * (M s t / M i j) + μ ^ 2 * r s t = c * (1 : Matrix (Fin (N + 1)) _ L) s t := fun s t => by
    have := congrFun (congrFun h s) t
    rw [← hB]
    nth_rw 1 [← o]
    exact this
  have w450000 := k 0 0
  have w456038 := k i j
  rw [Matrix.one_apply_eq, show M 0 0 = 0 by simp [hM], zero_div] at w450000
  rw [div_self z] at w456038
  have : ((e + 1 : ℕ) : L) * a ^ e = μ * ((1 : Matrix _ _ L) i j * r 0 0 - r i j) :=
    mul_left_cancel₀ (hμ.trans_ne z) (by linear_combination w456038 - (1 : Matrix (Fin (N + 1)) _ L) i j * w450000)
  replace := congrArg O.valuation this
  rw [map_mul, map_mul, map_pow, he, ha, a1, one_pow, one_mul, hμ] at this
  exact (this.le.trans (mul_le_of_le_one_right' (O.valuation.map_sub_le ((map_mul _ _ _).trans_le (mul_le_one' one (O.valuation_le_one _))) (O.valuation_le_one _)))).not_gt m1 |>.elim

end w675311.D.w438664

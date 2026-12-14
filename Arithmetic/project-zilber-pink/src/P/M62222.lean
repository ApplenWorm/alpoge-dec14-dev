import P.M14075

set_option autoImplicit false
noncomputable section
namespace w399838.H.G
open w581521 w581521.H w581521.w399875 Matrix w399838.K
open w810138.w527224 (w488775)
variable {s : Sc} {i j n : ℕ} {D : w063846}
theorem w476996 {R : ℕ} (h : w094225 D R) : Z (w975141 (w693945.w641148 h.w641148 (j := 6))) D := by
  have : w219439 (w975141 h.w641148) D.n 0 := ⟨h.sz.1⟩
  obtain ⟨a, a1, a2, a3⟩ : ∃ a : ℕ, w219439 (w975141 h.w641148) a 3 ∧ 1 ≤ (a : ℤ) ∧ ∀ i j, |w825663 D.L ℤ i j| ≤ a := ⟨D.n * D.n * (R * R) + 1, ⟨o097893 _ _ _⟩,
    by push_cast; exact le_add_of_nonneg_left (by positivity), fun i j => by
      have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 (h.sz.2 i j k))
      change |∑ k, ∑ l, D.L.c i k l * D.L.c j l k| ≤ _
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le (mul_le_mul (c i k l) (c j l k) (abs_nonneg _)
          R.cast_nonneg)))).trans ?_
      simp [mul_assoc]⟩
  have d : ∀ M : w427199 D.n ℤ, (∀ i j, |M i j| ≤ a) → |M.det| ≤ A 5 R := fun M m => (Matrix.det_le (abv := AbsoluteValue.abs) m).trans (by
    rw [Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast o097893 (w975141 h.w641148) (D.n.factorial * a ^ D.n) 5)
  have w934057 : ∀ i j, |(w825663 D.L ℤ).adjugate i j| ≤ A 5 R := fun i j => adjugate_apply (w825663 D.L ℤ) i j ▸ d _ fun k l => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [a2, zero_le_one.trans a2, a3 k l]
  have u : (A 5 R : ℤ) ≤ A 6 R := Int.ofNat_le.2 (w693945.w743159 (by decide))
  have k : ∀ (K : Type) [NormedField K], (∀ x : ℤ, ‖(x : K)‖ = |(x : ℝ)|) → w488775 (A 6 R) (w825663 D.L K) ∧ w488775 (A 6 R) (w825663 D.L K)⁻¹ :=
    fun K _ e => ⟨fun i j => (e _).trans_le (by exact_mod_cast (a3 i j).trans (Int.ofNat_le.2 (o097893 (w975141 h.w641148) a 6))), fun i j => by
      rw [show w825663 D.L K = (Int.castRingHom K).mapMatrix (w825663 D.L ℤ) from rfl, inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((e _).trans_le (by exact_mod_cast (w934057 i j).trans u))
      rw [eq_intCast, e]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1
        ((Int.cast_det _).trans_ne (L.w084195 (R := ℝ) D.mem))))⟩
  refine ⟨h.up (w693945.v381367 le_rfl), k ℝ fun _ => rfl, k ℂ Complex.norm_intCast, fun i j => ?_,
    ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le ((d _ a3).trans u))⟩⟩
  change |((_ * _ : ℤ) : ℝ)| ≤ A 6 R
  exact_mod_cast (abs_mul _ _).trans_le ((mul_le_mul (d _ a3) (w934057 i j) (abs_nonneg _) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast w693945.v665522 h.w641148 le_rfl le_rfl))
end w399838.H.G

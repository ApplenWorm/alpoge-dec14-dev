module
public import P.M48286
public import P.M32888

@[expose] public section

noncomputable section

open Polynomial
open w439130.V.w618655

namespace w439130.w250134

private theorem w407174 {Q : ℂ[X]} {M A : ℝ} {x y : ℂ} (hQ : ∀ n, ‖Q.coeff n‖ ≤ M)
    (hy : ‖y‖ ≤ 1) (hA : ‖(x - y)⁻¹‖ ≤ A) (n : ℕ) :
    ‖(Lagrange.basisDivisor x y * Q).coeff n‖ ≤ 2 * A * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hQ 0)
  have w671926 : 0 ≤ A := (norm_nonneg _).trans hA
  have hX : ‖(X * Q).coeff n‖ ≤ M := by
    rcases n with _ | n
    · simpa [coeff_X_mul_zero] using hM
    · rw [coeff_X_mul]; exact hQ n
  have hC : ‖y * Q.coeff n‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul hy (hQ n) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have w745081 : ‖((X - C y) * Q).coeff n‖ ≤ 2 * M := by
    rw [sub_mul, coeff_sub, coeff_C_mul]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [Lagrange.basisDivisor, mul_assoc, coeff_C_mul, norm_mul]
  calc ‖(x - y)⁻¹‖ * ‖((X - C y) * Q).coeff n‖ ≤ A * (2 * M) :=
        mul_le_mul hA w745081 (norm_nonneg _) w671926
    _ = 2 * A * M := by ring

private theorem w805830 {D j : ℕ} (hj : j ≤ D) (t : Finset ℕ)
    (ht : ∀ k ∈ t, k ≤ D ∧ k ≠ j) (n : ℕ) :
    ‖(∏ k ∈ t, Lagrange.basisDivisor (v272779 j) (v272779 k)).coeff n‖ ≤ (8 * ((D : ℝ) + 1) ^ 2) ^ t.card := by
  induction t using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    have hat := ht a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    refine (w407174 (fun m => ih (fun k hk => ht k (Finset.mem_insert_of_mem hk)) m)
      (w698744 a) (w994294 hj hat.1 hat.2.symm) n).trans (le_of_eq ?_)
    ring

theorem w364476 (D : ℕ) : w283597 D ≤ 1 + ((D : ℝ) + 1) ^ 2 * (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
  have hb : ∀ j ∈ Finset.range (D + 1), ∀ i,
      ‖(Lagrange.basis (Finset.range (D + 1)) v272779 j).coeff i‖ ≤ (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
    intro j hj i
    have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have key := w805830 hj' ((Finset.range (D + 1)).erase j)
      (fun k hk => ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hk)),
        Finset.ne_of_mem_erase hk⟩) i
    rwa [Finset.card_erase_of_mem hj, Finset.card_range, Nat.add_sub_cancel] at key
  rw [w283597]
  calc 1 + ∑ j ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (D + 1),
        ‖(Lagrange.basis (Finset.range (D + 1)) v272779 j).coeff i‖
      ≤ 1 + ∑ _j ∈ Finset.range (D + 1), ∑ _i ∈ Finset.range (D + 1), (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
        gcongr with j hj i _
        exact hb j hj i
    _ = 1 + ((D : ℝ) + 1) ^ 2 * (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem w040764 {G : ℕ → ℕ} (hG : w767388 G) {i b D : ℕ} (hD : D ≤ G^[i] b) :
    w283597 D ≤ (G^[i + 10] b : ℕ) := by
  have h1 : D + 1 ≤ G^[i + 1] b := hG.v749740 hD
  have h2 : (D + 1) * (D + 1) ≤ G^[i + 2] b := hG.v904578 h1 h1
  have w376869 : 8 ≤ G^[i + 2] b := hG.v764192 (by norm_num)
  have h3 : 8 * ((D + 1) * (D + 1)) ≤ G^[i + 3] b := hG.v904578 w376869 h2
  have h4 : (8 * ((D + 1) * (D + 1))) ^ D ≤ G^[i + 4] b := hG.v049081 h3 (hG.up hD (by omega))
  have h5 : (D + 1) * (D + 1) * (8 * ((D + 1) * (D + 1))) ^ D ≤ G^[i + 5] b :=
    hG.v904578 (hG.up h2 (by omega)) h4
  have w911673 : (D + 1) * (D + 1) * (8 * ((D + 1) * (D + 1))) ^ D + 1 ≤ G^[i + 10] b :=
    hG.up (hG.v749740 h5) (by omega)
  refine (w364476 D).trans ?_
  calc 1 + ((D : ℝ) + 1) ^ 2 * (8 * ((D : ℝ) + 1) ^ 2) ^ D
      = (((D + 1) * (D + 1) * (8 * ((D + 1) * (D + 1))) ^ D + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (G^[i + 10] b : ℕ) := Nat.cast_le.mpr w911673

end w439130.w250134

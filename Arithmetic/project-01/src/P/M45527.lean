module
public import P.M41247

noncomputable section

namespace w439130.w611278

open Real

private lemma w389677 (d : ℕ) :
    Summable (fun n : ℤ => (1 + |(n : ℝ)|) ^ d * exp (-(n : ℝ) ^ 2)) := by
  have hπ : (0 : ℝ) < π⁻¹ := inv_pos.mpr pi_pos
  have key : ∀ k : ℕ, Summable (fun n : ℤ => |(n : ℝ)| ^ k * exp (-(n : ℝ) ^ 2)) := by
    intro k
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hπ k).congr fun n => ?_
    have e : -π * (π⁻¹ * (n : ℝ) ^ 2 - 2 * 0 * |(n : ℝ)|) = -(n : ℝ) ^ 2 := by
      field_simp
      ring
    rw [Int.cast_abs, e]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((key 0).add (key d)).mul_left (2 ^ d))
  have hx : 0 ≤ |(n : ℝ)| := abs_nonneg _
  have hbound : (1 + |(n : ℝ)|) ^ d ≤ 2 ^ d * (|(n : ℝ)| ^ 0 + |(n : ℝ)| ^ d) := by
    rcases le_total |(n : ℝ)| 1 with h | h
    · calc (1 + |(n : ℝ)|) ^ d ≤ 2 ^ d := by
            exact pow_le_pow_left₀ (by positivity) (by linarith) d
        _ ≤ 2 ^ d * (|(n : ℝ)| ^ 0 + |(n : ℝ)| ^ d) := by
            have : 0 ≤ |(n : ℝ)| ^ d := by positivity
            have h2 : (0 : ℝ) ≤ 2 ^ d := by positivity
            nlinarith
    · calc (1 + |(n : ℝ)|) ^ d ≤ (2 * |(n : ℝ)|) ^ d :=
            pow_le_pow_left₀ (by positivity) (by linarith) d
        _ = 2 ^ d * |(n : ℝ)| ^ d := mul_pow _ _ _
        _ ≤ 2 ^ d * (|(n : ℝ)| ^ 0 + |(n : ℝ)| ^ d) := by
            have h2 : (0 : ℝ) ≤ 2 ^ d := by positivity
            nlinarith
  calc (1 + |(n : ℝ)|) ^ d * exp (-(n : ℝ) ^ 2)
      ≤ 2 ^ d * (|(n : ℝ)| ^ 0 + |(n : ℝ)| ^ d) * exp (-(n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hbound (exp_pos _).le
    _ = 2 ^ d * (|(n : ℝ)| ^ 0 * exp (-(n : ℝ) ^ 2) + |(n : ℝ)| ^ d * exp (-(n : ℝ) ^ 2)) := by
        ring

private lemma w486960 {h : ℤ → ℝ} (h0 : ∀ n, 0 ≤ h n) (hs : Summable h) :
    ∀ g : ℕ, Summable (fun k : Fin g → ℤ => ∏ i, h (k i))
  | 0 => Summable.of_finite
  | g + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    have hg := w486960 h0 hs g
    refine (Summable.mul_of_nonneg hs hg (fun n => h0 n)
      (fun k => Finset.prod_nonneg fun i _ => h0 (k i))).congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

private lemma w088761 {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have h1 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
    have h2 := ha j
    nlinarith

private lemma w201570 {g : ℕ} (d : ℕ) (k : Fin g → ℤ) :
    (1 + ∑ i, |(k i : ℝ)|) ^ d * exp (-∑ i, (k i : ℝ) ^ 2) ≤
      ∏ i, ((1 + |(k i : ℝ)|) ^ d * exp (-(k i : ℝ) ^ 2)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Finset.sum_neg_distrib, exp_sum]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity)
      (w088761 _ fun i => abs_nonneg _) d)
    (Finset.prod_nonneg fun i _ => (exp_pos _).le)

private lemma w772024 (g d : ℕ) :
    Summable (fun k : Fin g → ℤ =>
      (1 + ∑ i, |(k i : ℝ)|) ^ d * exp (-∑ i, (k i : ℝ) ^ 2)) :=
  Summable.of_nonneg_of_le (fun k => by positivity) (w201570 d)
    (w486960 (fun n => by positivity) (w389677 d) g)

private lemma w573460 {g : ℕ} {k : Fin g → ℤ} (hk : k ≠ 0) :
    1 ≤ ∑ i, (k i : ℝ) ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  rw [Pi.zero_apply] at hj
  have h1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k j ^ 2 := by
      have := Int.one_le_abs hj
      nlinarith [sq_abs (k j)]
    exact_mod_cast this
  exact h1.trans (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j))

public theorem w397657 : w550371 := by
  intro g d
  set W : (Fin g → ℤ) → ℝ := fun k =>
    (1 + ∑ i, |(k i : ℝ)|) ^ d * exp (-∑ i, (k i : ℝ) ^ 2) with hW
  have hWs : Summable W := w772024 g d
  have w547309 : ∀ k, 0 ≤ W k := fun k => by positivity
  refine ⟨exp 1 * ∑' k, W k, fun t A ht hA => ?_⟩
  have w671926 : 0 ≤ A := by linarith
  set F : (Fin g → ℤ) → ℝ := fun k =>
    (A * (1 + ∑ i, |(k i : ℝ)|)) ^ d * exp (-t * ∑ i, (k i : ℝ) ^ 2) with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => by positivity
  have w102697 : ∀ k, F k ≤ A ^ d * W k := by
    intro k
    simp only [hF, hW, mul_pow]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    refine exp_le_exp.mpr ?_
    have : 0 ≤ ∑ i, (k i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hFs : Summable F := Summable.of_nonneg_of_le hF0 w102697 (hWs.mul_left _)
  refine ⟨hFs, ?_⟩
  have hG : ∀ k, (if k = 0 then 0 else F k) ≤ A ^ d * exp (-t) * exp 1 * W k := by
    intro k
    split_ifs with hk
    · have := w547309 k
      positivity
    · have h1 := w573460 hk
      simp only [hF, hW, mul_pow]
      have he : exp (-t * ∑ i, (k i : ℝ) ^ 2) ≤
          exp (-t) * exp 1 * exp (-∑ i, (k i : ℝ) ^ 2) := by
        rw [← exp_add, ← exp_add]
        refine exp_le_exp.mpr ?_
        nlinarith
      have hp : 0 ≤ A ^ d * (1 + ∑ i, |(k i : ℝ)|) ^ d := by positivity
      calc A ^ d * (1 + ∑ i, |(k i : ℝ)|) ^ d * exp (-t * ∑ i, (k i : ℝ) ^ 2)
          ≤ A ^ d * (1 + ∑ i, |(k i : ℝ)|) ^ d *
              (exp (-t) * exp 1 * exp (-∑ i, (k i : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left he hp
        _ = A ^ d * exp (-t) * exp 1 *
              ((1 + ∑ i, |(k i : ℝ)|) ^ d * exp (-∑ i, (k i : ℝ) ^ 2)) := by ring
  have w391614 : Summable (fun k => if k = 0 then 0 else F k) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact hF0 k]) hG
      (hWs.mul_left _)
  calc ∑' k, (if k = 0 then 0 else F k) ≤ ∑' k, A ^ d * exp (-t) * exp 1 * W k :=
        w391614.tsum_le_tsum hG (hWs.mul_left _)
    _ = (exp 1 * ∑' k, W k) * A ^ d * exp (-t) := by
        rw [tsum_mul_left]
        ring

end w439130.w611278

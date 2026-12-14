module
public import P.M60889

@[expose] public section

namespace w439130.w409989

namespace w811959

private lemma w785413 {J i y : ℕ} (w513829 : 0 < J) (hi : 1 ≤ i) (h : (i - 1) / J = y) :
    y * J < i ∧ i ≤ y * J + J := by
  subst h
  have h1 := Nat.div_mul_le_self (i - 1) J
  have h2 := Nat.lt_div_mul_add (a := i - 1) w513829
  omega

private lemma w794562 {J t : ℕ} (w513829 : 0 < J) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t) :
    S.card < (S.filter (fun i => i ≤ t / J * J)).card + J := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => i ≤ t / J * J)
  have hsub : S.filter (fun i => ¬ i ≤ t / J * J) ⊆ Finset.Ioc (t / J * J) t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Ioc]
    exact ⟨by omega, (hS i hi.1).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have h2 := Nat.lt_div_mul_add (a := t) w513829
  omega

end w811959

open w811959 in
theorem w136370 : w811959 := by
  intro J t S w513829 hJt hS hcard
  have w632629 : 0 < J := w513829
  set B := t / J with w332491
  have hJB : J ≤ B := by
    rw [w332491, Nat.le_div_iff_mul_le w632629]
    nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le w632629 hJB
  have w517688 : B * J ≤ t := Nat.div_mul_le_self t J
  set S' := S.filter (fun i => i ≤ B * J) with w177208
  have hlt : S.card < S'.card + J := w794562 w632629 S hS
  have hmaps : ∀ i ∈ S', (i - 1) / J ∈ Finset.range B := by
    intro i hi
    rw [w177208, Finset.mem_filter] at hi
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul w632629]
    have := (hS i hi.1).1
    omega
  have w713276 : (Finset.range B).Nonempty := Finset.nonempty_range_iff.mpr hB0.ne'
  have hmul : (Finset.range B).card • ((S'.card : ℝ) / B) ≤ (S'.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul]
    have w816854 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [mul_div_cancel₀ _ w816854.ne']
  obtain ⟨y, hy, w593853⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps w713276 hmul
  rw [Finset.mem_range] at hy
  refine ⟨y * J, ?_, ?_⟩
  · have : (y + 1) * J ≤ B * J := Nat.mul_le_mul_right J hy
    nlinarith
  · have hsub : S'.filter (fun i => (i - 1) / J = y) ⊆
        S.filter (fun i => y * J < i ∧ i ≤ y * J + J) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hiS : i ∈ S := (Finset.mem_filter.mp hi.1).1
      exact ⟨hiS, w785413 w632629 (hS i hiS).1 hi.2⟩
    have hle : ((S'.filter (fun i => (i - 1) / J = y)).card : ℝ) ≤
        ((S.filter (fun i => y * J < i ∧ i ≤ y * J + J)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans ?_ (le_trans w593853 hle)
    have w816854 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [le_div_iff₀ w816854]
    have w902241 : (J : ℝ) ≤ B := by exact_mod_cast hJB
    have w781423 : (B : ℝ) * J ≤ t := by exact_mod_cast w517688
    have w392809 : (S.card : ℝ) < S'.card + J := by exact_mod_cast hlt
    have w354342 : ((J : ℝ) / 7 - 1) * B = (B * J) / 7 - B := by ring
    rw [w354342]
    linarith

end w439130.w409989

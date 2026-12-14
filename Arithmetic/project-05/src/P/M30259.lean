module
public import P.M47958

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial Filter

private lemma w726003 (z₀ : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ z : ℕ, z₀ ≤ z ∧ 2 * K * Real.log z / z ≤ c := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul (2 * K)
  rw [mul_zero] at h'
  obtain ⟨z, hz, hz₀⟩ := ((h'.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop z₀)).exists
  refine ⟨z, hz₀, le_of_eq_of_le ?_ hz.le⟩
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  ring

private lemma w055229 {l z : ℕ} (hl : l.Prime) (w475613 : l ≤ z) : l ^ 2 ∣ w920495 z := by
  unfold w920495 primorial
  exact pow_dvd_pow_of_dvd
    (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le w475613), hl⟩)) 2

private lemma w713687 {f : ℤ[X]} {z n : ℕ} (hS : n % w920495 z ∈ v124596 f z)
    (hsq : ¬ Squarefree (f.eval (n : ℤ))) :
    ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨l, hl, hdvd⟩ := hsq
  have w787450 : (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) := by
    rw [sq, ← Int.natCast_mul]
    exact Int.natCast_dvd.2 hdvd
  refine ⟨l, hl, ?_, w787450⟩
  by_contra w475613
  push Not at w475613
  apply (Finset.mem_filter.1 hS).2.2 l (Finset.mem_range.2 (Nat.lt_succ_of_le w475613)) hl
  have hQ : (l : ℤ) ^ 2 ∣ ((w920495 z : ℕ) : ℤ) := by exact_mod_cast w055229 hl w475613
  have hdiff : ((w920495 z : ℕ) : ℤ) ∣ (n : ℤ) - ((n % w920495 z : ℕ) : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod n (w920495 z))
    push_cast at h
    exact ⟨((n / w920495 z : ℕ) : ℤ), by push_cast; linarith⟩
  have h2 := (hQ.trans hdiff).trans (sub_dvd_eval_sub _ _ f)
  simpa using dvd_sub w787450 h2

private lemma w024123 {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) {n : ℕ} (h0 : n = 0 → b = 0) :
    b / (n : ℝ) ^ x ≤ b := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [h0 hn]
  · exact div_le_self hb (Real.one_le_rpow (by exact_mod_cast hn) hx)

private lemma w690924 {t A B D : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (h : ∀ n, t n ≤ A n + B n + D n)
    (hA : Summable A) (hB : Summable B) (hD : Summable D) :
    ∑' n, t n ≤ ∑' n, A n + ∑' n, B n + ∑' n, D n := by
  have hs := (hA.add hB).add hD
  have hle := Summable.tsum_le_tsum h (hs.of_nonneg_of_le ht h) hs
  rwa [Summable.tsum_add (hA.add hB) hD, Summable.tsum_add hA hB] at hle

open scoped Classical in
theorem w421096 (hB : w296216) (hP : w040474) (hA : w954995)
    (hL : w203669) (hT : w063920) : w956621 := by
  intro f η hsep w795580 hloc hη w863501 w373821
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have w029106 : f ≠ 0 := fun h => by simp [h] at w795580
  obtain ⟨c₀, hc₀, w912463⟩ := hA f hsep w795580 hloc
  obtain ⟨z₀, K, hK⟩ := hB f η hsep w795580 hη w863501 w373821
  obtain ⟨z, w168084, hz⟩ := w726003 z₀ (max K 0) (half_pos hc₀)
  obtain ⟨w290879, w543904⟩ := hK z w168084
  have hQ : 1 ≤ w920495 z := pow_pos (primorial_pos z) 2
  have w181020 : ∀ a ∈ v124596 f z, a < w920495 z ∧ a.Coprime (w920495 z) := fun a ha =>
    ⟨Finset.mem_range.1 (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.1⟩
  obtain ⟨C₁, hC₁⟩ := hL (w920495 z) (v124596 f z) hQ w181020
  have w531659 : c₀ ≤ ((v124596 f z).card : ℝ) / (w920495 z).totient :=
    (le_div_iff₀ (by exact_mod_cast Nat.totient_pos.2 hQ)).2 (w912463 z)
  have hroots : {n : ℕ | f.eval (n : ℤ) = 0}.Finite :=
    ((Polynomial.finite_setOfPred_isRoot w029106).preimage Nat.cast_injective.injOn).subset fun n hn => hn
  obtain ⟨N, hN⟩ := (hfin.union hroots).bddAbove
  have hα : 0 ≤ max K 0 * Real.log z / z :=
    div_nonneg (mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg z)) (Nat.cast_nonneg z)
  obtain ⟨CP, w095606⟩ := hP
    (fun n => if n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ)
      then Real.log n else 0) (max K 0 * Real.log z / z) w290879 (η / 2)
    (fun n => by split_ifs <;> simp [Real.log_natCast_nonneg]) hα (by linarith) (by linarith) (fun X => by
      have h := w543904 X
      rw [Finset.sum_filter] at h
      refine h.trans ?_
      have hnn : 0 ≤ (X : ℝ) * Real.log z / z :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg z)) (Nat.cast_nonneg _)
      have hKX : K * X * Real.log z / z ≤ max K 0 * Real.log z / z * X :=
        calc K * X * Real.log z / z = K * (X * Real.log z / z) := by ring
          _ ≤ max K 0 * (X * Real.log z / z) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
          _ = max K 0 * Real.log z / z * X := by ring
      linarith)
  obtain ⟨w825489, w364377⟩ := hT
  set M : ℝ := max (C₁ + w825489 + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP) 0 + 1 with hM
  have w931902 : 0 < M := by positivity
  set δ : ℝ := min 1 (c₀ / (4 * M))
  have w082940 : 0 < δ := lt_min one_pos (by positivity)
  have hx1 : (1 : ℝ) < 1 + δ := by linarith
  have hx2 : 1 + δ ≤ 2 := by linarith [min_le_left 1 (c₀ / (4 * M))]
  have hx0 : (0 : ℝ) ≤ 1 + δ := by linarith
  have hsub : 1 + δ - 1 = δ := by ring
  obtain ⟨w088767, w348618⟩ := w095606 (1 + δ) hx1 hx2
  obtain ⟨w666939, w010422⟩ := w364377 (1 + δ) hx1
  have w800715 := hC₁ (1 + δ) hx1 hx2
  rw [hsub] at w800715 w348618
  have w734527 : Summable fun n : ℕ =>
      (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) :=
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by
      rw [ite_eq_right (fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))), zero_div]
  have w896707 : ∑' n : ℕ, (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) ≤
      ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => by
      rw [ite_eq_right (fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))), zero_div]]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]
    exact w024123 hx0 ArithmeticFunction.vonMangoldt_nonneg fun h => by simp [h]
  have w974735 := w690924
    (t := fun n : ℕ => (if n % w920495 z ∈ v124596 f z then ArithmeticFunction.vonMangoldt n else 0) /
      (n : ℝ) ^ (1 + δ))
    (fun n => div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg])
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n => by
      have hpos : 0 ≤ (n : ℝ) ^ (1 + δ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have h1 : 0 ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]) hpos
      have h2 : 0 ≤ (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]) hpos
      have h3 : 0 ≤ (if n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ)
          then Real.log n else 0) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [Real.log_natCast_nonneg]) hpos
      by_cases hnS : n % w920495 z ∈ v124596 f z
      swap
      · rw [ite_eq_right hnS, zero_div]
        linarith
      rw [ite_eq_left hnS]
      by_cases hp : n.Prime
      swap
      · rw [ite_eq_right hp]
        linarith
      by_cases hnN : n ≤ N
      · rw [ite_eq_left hnN]
        linarith
      have hsq : ¬ Squarefree (f.eval (n : ℤ)) := fun h => hnN (hN (Or.inl ⟨hp, h⟩))
      have h0 : f.eval (n : ℤ) ≠ 0 := fun h => hnN (hN (Or.inr h))
      have w500537 : n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) :=
        ⟨hp, h0, w713687 hnS hsq⟩
      rw [ite_eq_left w500537]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at h1 h2 ⊢
      linarith)
    w666939 w734527 w088767
  have w327511 : 2 * (max K 0 * Real.log z / z) = 2 * max K 0 * Real.log z / z := by ring
  have hα2 : 2 * (max K 0 * Real.log z / z) / δ ≤ c₀ / 2 / δ :=
    div_le_div_of_nonneg_right (by linarith) w082940.le
  have w775812 : c₀ / δ ≤ ((v124596 f z).card : ℝ) / (w920495 z).totient / δ :=
    div_le_div_of_nonneg_right w531659 w082940.le
  have w619423 : 2 * M ≤ c₀ / 2 / δ := by
    have h := div_le_div_of_nonneg_left (by linarith : 0 ≤ c₀ / 2) w082940 (min_le_right 1 (c₀ / (4 * M)))
    have he : c₀ / 2 / (c₀ / (4 * M)) = 2 * M := by field_simp; ring
    linarith
  have hsplit : c₀ / δ = c₀ / 2 / δ + c₀ / 2 / δ := by ring
  have w625586 : C₁ + w825489 + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP < M := by
    rw [hM]; linarith [le_max_left (C₁ + w825489 + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP) 0]
  linarith

end w439130.w859866

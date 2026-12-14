module
public import P.M60889

@[expose] public section

namespace w439130.w409989

namespace w606353

theorem w353936 (Q : ℕ → Prop) (B : ℝ) (hB : 0 ≤ B) (x₁ : ℕ) (hx₁ : 1 ≤ x₁)
    (h : ∀ x : ℕ, x₁ ≤ x → ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Q m}.ncard : ℝ) ≤ B * x) (N : ℕ) :
    ({m : ℕ | x₁ ≤ m ∧ m ≤ N ∧ Q m}.ncard : ℝ) ≤ 2 * B * N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h1 : N < x₁
    · have hempty : {m : ℕ | x₁ ≤ m ∧ m ≤ N ∧ Q m} = ∅ := by
        ext m
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hm hmN
        omega
      rw [hempty, Set.ncard_empty, Nat.cast_zero]
      positivity
    by_cases h2 : N < 2 * x₁
    · have hsub : {m : ℕ | x₁ ≤ m ∧ m ≤ N ∧ Q m} ⊆ {m : ℕ | x₁ ≤ m ∧ m ≤ 2 * x₁ ∧ Q m} :=
        fun m ⟨hm1, hmN, w710219⟩ => ⟨hm1, by omega, w710219⟩
      have hfin : {m : ℕ | x₁ ≤ m ∧ m ≤ 2 * x₁ ∧ Q m}.Finite :=
        (Set.finite_Iic (2 * x₁)).subset fun m hm => hm.2.1
      have hle := Set.ncard_le_ncard hsub hfin
      have hx : (x₁ : ℝ) ≤ N := by exact_mod_cast (by omega : x₁ ≤ N)
      calc ({m : ℕ | x₁ ≤ m ∧ m ≤ N ∧ Q m}.ncard : ℝ)
          ≤ ({m : ℕ | x₁ ≤ m ∧ m ≤ 2 * x₁ ∧ Q m}.ncard : ℝ) := by exact_mod_cast hle
        _ ≤ B * x₁ := h x₁ le_rfl
        _ ≤ 2 * B * N := by nlinarith
    · set M := N / 2 with hM
      have hMN : M < N := by omega
      have hsub : {m : ℕ | x₁ ≤ m ∧ m ≤ N ∧ Q m} ⊆
          {m : ℕ | x₁ ≤ m ∧ m ≤ M ∧ Q m} ∪ {m : ℕ | M + 1 ≤ m ∧ m ≤ 2 * (M + 1) ∧ Q m} := by
        rintro m ⟨hm1, hmN, w710219⟩
        by_cases hmM : m ≤ M
        · exact Or.inl ⟨hm1, hmM, w710219⟩
        · exact Or.inr ⟨by omega, by omega, w710219⟩
      have hfin : ({m : ℕ | x₁ ≤ m ∧ m ≤ M ∧ Q m} ∪
          {m : ℕ | M + 1 ≤ m ∧ m ≤ 2 * (M + 1) ∧ Q m}).Finite :=
        ((Set.finite_Iic M).subset fun m hm => hm.2.1).union
          ((Set.finite_Iic (2 * (M + 1))).subset fun m hm => hm.2.1)
      have hle := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
      have hA := ih M hMN
      have hD := h (M + 1) (by omega)
      have w889174 : ((2 * M : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * M ≤ N)
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      push_cast at w889174 hD
      calc ({m : ℕ | x₁ ≤ m ∧ m ≤ N ∧ Q m}.ncard : ℝ)
          ≤ ({m : ℕ | x₁ ≤ m ∧ m ≤ M ∧ Q m}.ncard : ℝ) +
              ({m : ℕ | M + 1 ≤ m ∧ m ≤ 2 * (M + 1) ∧ Q m}.ncard : ℝ) := by exact_mod_cast hle
        _ ≤ 2 * B * M + B * (M + 1) := add_le_add hA hD
        _ ≤ 2 * B * N := by nlinarith

end w606353

open w606353 in
theorem w787953 : w606353 := by
  intro hT k hk
  obtain ⟨C, x₀, hC⟩ := hT k hk
  refine ⟨2 * max C 0, max x₀ 1, le_max_right _ _, fun N t ht => ?_⟩
  have w256465 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hB : 0 ≤ max C 0 / (t : ℝ) ^ k := div_nonneg (le_max_right _ _) w256465.le
  have key := w353936
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))
    (max C 0 / (t : ℝ) ^ k) hB (max x₀ 1) (le_max_right _ _) (fun x hx => by
      have h := hC x t ((le_max_left _ _).trans hx) ht
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      calc _ ≤ C * x / (t : ℝ) ^ k := h
        _ ≤ max C 0 * x / (t : ℝ) ^ k := by
          gcongr
          exact le_max_left _ _
        _ = max C 0 / (t : ℝ) ^ k * x := by ring) N
  calc _ ≤ 2 * (max C 0 / (t : ℝ) ^ k) * N := key
    _ = 2 * max C 0 * N / (t : ℝ) ^ k := by ring

end w439130.w409989

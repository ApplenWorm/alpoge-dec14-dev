import P.M76444

noncomputable section

namespace w439130.w893729.v425721

open Filter IntermediateField
open scoped Pointwise Classical

namespace w625851

theorem w732570 {K : Type} [Field K] [CharZero K] (s : Set K) :
    adjoin ℚ (insert 1 s) = adjoin ℚ s := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro x (rfl | hx)
    · exact one_mem _
    · exact subset_adjoin _ _ hx
  · exact adjoin.mono _ _ _ (Set.subset_insert _ _)

end w625851

theorem w837032 : w063110 := by
  intro _ halg w067279 I U K _ _ _ φ κ _ a hφ ha ι _ c
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  obtain ⟨h1, h2, h3⟩ := w067279 I U K φ κ a hφ ha
  set H : Finset K := insert 1 (Finset.univ.image a) with hH
  set S : Finset K := insert 1 (Finset.univ.image c) with hS
  have w119855 : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hS1 : (1 : K) ∈ S := Finset.mem_insert_self _ _
  have hE : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    rw [← w625851.w732570 (Set.range a)]
    congr 1
    simp [H]
  have w627908 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := hE ▸ ha
  obtain ⟨f, n, hf, hdom⟩ := halg K H S w119855 w627908
  have w787571 : ∃ s ∈ H, s ≠ 0 := ⟨1, w119855, one_ne_zero⟩
  have w460370 : ∃ s ∈ S, s ≠ 0 := ⟨1, hS1, one_ne_zero⟩
  have w030438 : ∀ k : ℕ, ∃ s ∈ H ^ k, s ≠ 0 := fun k => ⟨1 ^ k, Finset.pow_mem_pow w119855, by simp⟩
  have w341693 : ∃ s ∈ {f} * S, s ≠ 0 :=
    ⟨f * 1, Finset.mul_mem_mul (Finset.mem_singleton_self f) hS1, by simpa using hf⟩
  have w462571 : ∀ k : ℕ, ∀ᶠ i in U, v840495 (φ i) (H ^ k) = k * v840495 (φ i) H := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h2]; simp
    | succ k ih =>
      filter_upwards [(h1 (H ^ k) H (w030438 k) w787571).1, ih] with i hi hik
      rw [pow_succ, hi.2, hik]
      push_cast
      ring
  obtain ⟨C, hC⟩ := (h1 ({f} * S) (H ^ n) w341693 (w030438 n)).2 hdom
  refine ⟨n + |C|, ?_⟩
  filter_upwards [hC, w462571 n, (h1 {f} S ⟨f, Finset.mem_singleton_self f, hf⟩ w460370).1,
    (h1 H H w787571 w787571).1, h3 κ a, h3 ι c] with i w690237 hni w296595 w152520 w757326 hSt
  rw [w296595.2, h2, zero_add, hni, hSt, w757326] at w690237
  rw [w757326] at w152520
  have h0 := w152520.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [abs_nonneg C, le_abs_self C, mul_nonneg (abs_nonneg C) h0, mul_nonneg hn h0]

end w439130.w893729.v425721

module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open NumberField w596018

variable {k : Type} [Field k] [NumberField k]

private theorem w905189 (V : w596018 k) (θ : 𝓞 k) (hθ : θ ≠ 0)
    (i j : Fin (2 * V.M + 1 + 1)) (a b : Fin (V.M + 1)) (ha : (i : ℕ) / 2 = a)
    (hb : (j : ℕ) / 2 = b) :
    V.w335257 θ i / V.w335257 θ j =
      algebraMap k V.K ((θ : k) ^ ((i : ℕ) % 2) / (θ : k) ^ ((j : ℕ) % 2)) *
        (V.coord a / V.coord b) := by
  have w826368 : (θ : k) ≠ 0 := by exact_mod_cast hθ
  have hc : algebraMap k V.K (θ : k) ≠ 0 := (map_ne_zero _).2 w826368
  have ha' : (⟨(i : ℕ) / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = a := Fin.ext ha
  have hb' : (⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ : Fin (V.M + 1)) = b := Fin.ext hb
  have h0 := V.w979042 0
  have ha0 := V.w979042 a
  have w055743 := V.w979042 b
  simp only [w335257, w741981, ha', hb', map_div₀, map_pow]
  field_simp

private theorem w115489 {α : k} (h : IntermediateField.adjoin ℚ {α} = ⊤) :
    IntermediateField.adjoin ℚ {α⁻¹} = ⊤ := by
  refine eq_top_iff.2 (h ▸ ?_)
  rw [IntermediateField.adjoin_simple_le_iff]
  simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self ℚ α⁻¹)

private theorem w409437 (V : w596018 k)
    {R : Subalgebra ℚ V.K} {α : k} (h : IntermediateField.adjoin ℚ {α} = ⊤)
    (hα : algebraMap k V.K α ∈ R) (r : k) : algebraMap k V.K r ∈ R := by
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have h2 : Algebra.adjoin ℚ {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, h,
      IntermediateField.top_toSubalgebra]
  have hr : r ∈ Algebra.adjoin ℚ {α} := h2 ▸ Algebra.mem_top
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hα
  | algebraMap q =>
    rw [eq_ratCast (algebraMap ℚ k), map_ratCast, ← eq_ratCast (algebraMap ℚ V.K)]
    exact R.algebraMap_mem q
  | add x y _ _ hx hy => simpa using R.add_mem hx hy
  | mul x y _ _ hx hy => simpa using R.mul_mem hx hy

theorem w993470 : w559421 := by
  intro k _ _ V θ hθ hgen j
  have w826368 : (θ : k) ≠ 0 := by exact_mod_cast hθ
  have hj := j.isLt
  set b : Fin (V.M + 1) := ⟨j / 2, by omega⟩ with w860044
  apply Set.Subset.antisymm
  · intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have hi := i.isLt
      change V.w335257 θ i / V.w335257 θ j ∈ _
      rw [w905189 V θ hθ i j ⟨i / 2, by omega⟩ b rfl rfl]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin ⟨_, rfl⟩)
    | algebraMap q =>
      rw [eq_ratCast (algebraMap ℚ V.K), ← map_ratCast (algebraMap k V.K)]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · set R := Algebra.adjoin ℚ (Set.range fun i => V.w335257 θ i / V.w335257 θ j)
    have hmem : ∀ i, V.w335257 θ i / V.w335257 θ j ∈ R := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    have hconst : ∀ r : k, algebraMap k V.K r ∈ R := by
      have h0 := hmem ⟨2 * (j / 2) + (1 - j % 2), by omega⟩
      rw [w905189 V θ hθ _ j b b (by simp [w860044]; omega) rfl,
        div_self (V.w979042 b), mul_one] at h0
      have w354342 : (2 * ((j : ℕ) / 2) + (1 - (j : ℕ) % 2)) % 2 = 1 - (j : ℕ) % 2 := by omega
      simp only [w354342] at h0
      rcases Nat.mod_two_eq_zero_or_one j with he | he
      · simp only [he, Nat.sub_zero, pow_one, pow_zero, div_one] at h0
        exact w409437 V hgen h0
      · simp only [he, Nat.sub_self, pow_one, pow_zero, one_div] at h0
        exact w409437 V (w115489 hgen) h0
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha := a.isLt
      have h0 := hmem ⟨2 * a + j % 2, by omega⟩
      have h1 : (2 * (a : ℕ) + (j : ℕ) % 2) % 2 = (j : ℕ) % 2 := by omega
      rw [w905189 V θ hθ _ j a b (by simp; omega) rfl] at h0
      simpa only [h1, div_self (pow_ne_zero _ w826368), map_one, one_mul] using h0
    | algebraMap r => exact hconst r
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | mul x y _ _ hx hy => exact R.mul_mem hx hy

end w439130.V.w052580

module
public import P.M73884

@[expose] public section

noncomputable section
namespace w439130.V.v651840

theorem w910200 {M ι : Type} [Field M] [CharZero M] (s : Finset ι) (f : ι → Derivation ℚ M M) (x : M) :
    (∑ b ∈ s, f b) x = ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem w358577 {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    w693344 D (Function.update τ a g) =
      ((Matrix.of fun b i => D b (τ i) / τ i).updateCol a fun b => D b g / g).det := by
  unfold w693344
  congr 1
  ext b i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem w763997 {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    (∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / w693344 D τ) • D b) g / g =
      w693344 D (Function.update τ a g) / w693344 D τ := by
  rw [w358577, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, w910200]
  simp only [Derivation.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem w496485 : w357287 := by
  classical
  intro M _ _ O t D Ξ τ₀ w242663 hJ₀
  let S := (Fintype.piFinset fun _ : Fin t => Ξ).filter fun τ => w693344 D τ ≠ 0
  have w209012 : τ₀ ∈ S := by simp [S, Fintype.mem_piFinset, w242663, hJ₀]
  obtain ⟨τ₁, hτ₁, w320769⟩ := S.exists_max_image (fun τ => O.valuation (w693344 D τ)) ⟨τ₀, w209012⟩
  let S' := S.filter fun τ => O.valuation (w693344 D τ) = O.valuation (w693344 D τ₁)
  have hS₁ : τ₁ ∈ S' := by simp [S', hτ₁]
  obtain ⟨τ, hτ, hmax⟩ := S'.exists_max_image
    (fun τ => (Finset.univ.filter fun a => O.valuation (τ a) = 1).card) ⟨τ₁, hS₁⟩
  have w438600 : τ ∈ S := (Finset.mem_filter.1 hτ).1
  have w509497 : O.valuation (w693344 D τ) = O.valuation (w693344 D τ₁) := (Finset.mem_filter.1 hτ).2
  have w798861 : ∀ a, τ a ∈ Ξ := Fintype.mem_piFinset.1 (Finset.mem_filter.1 w438600).1
  have w845335 : w693344 D τ ≠ 0 := (Finset.mem_filter.1 w438600).2
  have hpos : 0 < O.valuation (w693344 D τ) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 w845335
  refine ⟨τ, fun a => ∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / w693344 D τ) • D b, w798861, w845335,
    fun a g => w763997 D τ a g, fun a g hg => ?_⟩
  dsimp only [w352120]
  rw [w763997]
  have hu : ∀ i, Function.update τ a g i ∈ Ξ := by
    intro i
    by_cases h : i = a
    · subst h; simpa using hg
    · simpa [Function.update_of_ne h] using w798861 i
  rw [Valuation.map_div]
  by_cases h0 : w693344 D (Function.update τ a g) = 0
  · rw [h0, Valuation.map_zero, zero_div]
    exact ⟨zero_le, fun _ _ => zero_lt_one⟩
  have w625383 : Function.update τ a g ∈ S := by simp [S, Fintype.mem_piFinset, hu, h0]
  have hle : O.valuation (w693344 D (Function.update τ a g)) ≤ O.valuation (w693344 D τ) :=
    w509497 ▸ w320769 _ w625383
  refine ⟨(div_le_one₀ hpos).2 hle, fun hna hgu => (div_lt_one₀ hpos).2 ?_⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have w082803 : Function.update τ a g ∈ S' := by simp [S', w625383, heq, w509497]
  have hcard := hmax _ w082803
  refine absurd hcard (not_le.2 (Finset.card_lt_card ?_))
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, by simp [hgu], by simp [hna]⟩
  intro i hi
  have hi' : O.valuation (τ i) = 1 := (Finset.mem_filter.1 hi).2
  have hia : i ≠ a := fun h => hna (h ▸ hi')
  simp [Function.update_of_ne hia, hi']

end w439130.V.v651840

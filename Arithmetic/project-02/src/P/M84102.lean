import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

private theorem v574921 {n : ℕ} (β : Valuation w687479 ℝ≥0) (A : Matrix (Fin n) (Fin n) w687479) (h : ∀ i j, β (A i j) < 1)
    (a : Fin n → w687479) : ⨆ j, v115716 β (a j + ∑ i, a i * A i j) = ⨆ j, v115716 β (a j) := by
  rcases isEmpty_or_nonempty (Fin n) with _ | _
  · simp
  obtain ⟨k, hk⟩ := Finite.exists_max fun j => β (a j)
  refine le_antisymm (ciSup_le fun j => le_ciSup_of_le (Finite.bddAbove_range _) k (NNReal.coe_le_coe.mpr
    (β.map_add_le (hk j) (β.map_sum_le fun i _ => ?_)))) (ciSup_le fun j =>
      le_ciSup_of_le (Finite.bddAbove_range _) k (NNReal.coe_le_coe.mpr ((hk j).trans ?_)))
  · rw [map_mul]
    exact (mul_le_of_le_one_right' (h i j).le).trans (hk i)
  by_cases h0 : β (a k) = 0
  · simp [h0]
  refine (β.map_add_eq_of_lt_left (β.map_sum_lt h0 fun i _ => ?_)).ge
  rw [map_mul]
  exact (mul_le_mul_left (hk i) _).trans_lt (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr h0) (h i k))

theorem w357282 : w400715 := by
  intro T K _ _ _ X s b hb β W g ν G G' h2 hG hA
  have cs : ∀ {c ρ μ}, 0 < ρ → v930162 β X.x c ρ μ → ∀ a, μ (algebraMap w687479 K a) = β a := fun {c ρ μ} hρ hμ a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly w687479 β c ρ hρ).const] at this
    exact_mod_cast this
  have w942729 : ∀ {c ρ μ}, 0 < ρ → v930162 β X.x c ρ μ → ∀ w ∈ W, ∀ (m : ℕ) (f : K →ₗ[w687479] K),
      (∀ j, μ (f (G w j)) * ρ ^ m ≤ 1) → ∀ i, μ (f (G' w i)) * ρ ^ m ≤ 1 ∧
        (μ (f (G w i)) * ρ ^ m < 1 → μ (f (G' w i)) * ρ ^ m < 1) := fun {c ρ μ} hρ hμ w hw m f hf i => by
    obtain ⟨A, a1, a2⟩ := hA w hw
    lift ρ to ℝ≥0 using hρ.le
    have p : 0 < ρ ^ m := pow_pos hρ m
    simp only [← NNReal.coe_pow, ← NNReal.coe_mul, NNReal.coe_le_one, NNReal.coe_lt_one, ← le_div_iff₀ p,
      ← lt_div_iff₀ p] at hf ⊢
    have : μ (∑ j, f (A i j • G w j)) < 1 / ρ ^ m := μ.map_sum_lt (one_div_pos.mpr p).ne' fun j _ => by
      rw [map_smul, Algebra.smul_def, map_mul, cs hρ hμ]
      exact (mul_le_mul_right (hf j) _).trans_lt (mul_lt_of_lt_one_left (one_div_pos.mpr p) (a1 i j))
    rw [a2, map_add, map_sum]
    exact ⟨μ.map_add_le (hf i) this.le, fun h => μ.map_add_lt h this⟩
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hμ => (w942729 hρ hμ w hw w .id (fun j => hG.low w hw j c ρ hρ μ hμ) j).1,
    fun i => ?_⟩
  · obtain ⟨A, a1, a2⟩ := hA w hw
    obtain ⟨n1, w570428⟩ := hG.w305471 w hw
    have e : ∀ a : Fin (dim g w) → w687479, ∑ i, a i • G' w i = ∑ j, (a j + ∑ i, a i * A i j) • G w j := fun a => by
      simp only [a2, smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
    have e' : ∀ a j, (1 + A).vecMulLinear a j = a j + ∑ i, a i * A i j := fun a j => by
      rw [Matrix.vecMulLinear_apply, Matrix.vecMul_add, Matrix.vecMul_one]
      rfl
    refine ⟨n1 ▸ Submodule.ext fun φ => ?_, fun a => by rw [e, ← v574921 β A a1]; exact w570428 _⟩
    simp only [Submodule.mem_span_range_iff_exists_fun, e, ← e']
    refine ((LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero (1 + A).vecMulLinear).mpr
      fun a ha => funext fun j => ?_)).exists (p := fun c => ∑ j, c j • G w j = φ)).symm
    have := (le_ciSup (Finite.bddAbove_range fun j => v115716 β (a j)) j).trans (v574921 β A a1 a).ge
    simp only [← e', ha, v115716, Pi.zero_apply, map_zero, NNReal.coe_zero, Real.iSup_const_zero] at this
    simpa using this.antisymm (NNReal.coe_nonneg _)
  · obtain ⟨Z, w512847⟩ := hG.thin i
    refine ⟨Z, fun ρ hρ hz μ hμ => ⟨fun w hw j j' => ?_, fun j hj =>
      (w942729 hρ hμ 2 h2 2 .id (fun j => hG.low 2 h2 j _ ρ hρ μ hμ) j).2 ((w512847 ρ hρ hz μ hμ).2 j hj)⟩⟩
    have z := (w512847 ρ hρ hz μ hμ).1 w hw
    have w617143 := fun k => (w942729 hρ hμ w hw (2 * w + 1) (.mulRight w687479 (X.D (G w k)) - .mulLeft w687479 (G w k) ∘ₗ X.D)
      (fun j => (z j k).le) j).2 (z j k)
    exact (w942729 hρ hμ w hw (2 * w + 1) (.mulLeft w687479 (G' w j) ∘ₗ X.D - .mulRight w687479 (X.D (G' w j)))
      (fun k => (w617143 k).le) j').2 (w617143 j')

end w439130.w893729.v010040

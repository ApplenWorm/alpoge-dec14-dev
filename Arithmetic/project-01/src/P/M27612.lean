import P.M89658

noncomputable section
namespace w439130.w906888.w682013.v992012
open NumberField Module w439130.v896959

variable {F : Type} [Field F] [NumberField F]

private theorem w530929 : 0 ≤ w836812 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem w993316 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ w848556 F := by
  have := w530929 (F := F)
  unfold w848556
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem w219515 : 0 ≤ w848556 F :=
  le_trans (by positivity) (w993316 (F := F))

private theorem w381760 (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem w842794 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem w036816 : w168457 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [w168457, h]

private theorem w526611 : w168457 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [w168457, h]

private theorem w763970 (x : 𝓞 F) : house (x : F) ≤ Real.exp (w168457 x) := by
  rw [w168457, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem w653083 {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : w826149 F ω)
    (j : Fin (finrank ℚ F)) : w168457 (ω j) ≤ w848556 F := by
  have hS : 1 ≤ w423536 F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp w530929
  calc w168457 (ω j) ≤ Real.log (w423536 F * Real.exp (w836812 F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.w671160 j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, w423536, Real.log_exp]
    _ ≤ w848556 F := by
        unfold w848556
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem w378948 : w883987 := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have w579870 : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := w842794 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), w381760 _ w579870, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact w036816.trans_le w219515
      | some j => exact w653083 hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, w526611]
      exact w219515
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (w848556 F + w168457 x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : w423536 F ≤ Real.exp (w848556 F) :=
            Real.exp_le_exp.2 w993316
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ w423536 F * house (x : F) := hω.w721637 x j
            _ ≤ Real.exp (w848556 F) * Real.exp (w168457 x) :=
              mul_le_mul hS (w763970 x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (w848556 F + w168457 x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end w439130.w906888.w682013.v992012

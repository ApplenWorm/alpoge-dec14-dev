import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w422651 : w691696 := by
  intro T hb h1 h2 h3 h4 h5 g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, 26 * (g - 1), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b w751357 rfl r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = w236986 Ω F - 1 := ⟨_, rfl⟩
  have g2 : 1 ≤ γ := by
    have : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = 28 * γ * η := ⟨ε / (28 * γ), by positivity, by field_simp⟩
  obtain ⟨κ, w450000, w456038, w475049⟩ := w267866.v607117 hB β (s := ⟨Real.exp (-(δ + η)), (Real.exp_pos _).le⟩)
    (s' := ⟨Real.exp (-δ), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
  replace w456038 : Real.exp (-(δ + η)) < β.1 κ := w456038
  replace w475049 : β.1 κ < Real.exp (-δ) := w475049
  have w303567 : β.1 κ ≤ 1 := by exact_mod_cast w475049.le.trans (Real.exp_le_one_iff.mpr (by linarith))
  have w824431 : w553964 (β.1 κ) ≤ δ + η := neg_le.mp ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans w456038)).mpr w456038.le)
  have w091031 : β.1 κ ≠ 0 := (map_ne_zero _).mpr w450000
  have w702372 : ∀ c : Ω, c ≠ 0 → β.1 c ≤ 1 → 0 ≤ w553964 (β.1 c) := fun c c0 c1 =>
    w094607 ▸ (w240364 one_ne_zero ((map_ne_zero _).mpr c0)).mpr c1
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b w751357 w _ (G w) δ κ
    (by simp at hw; omega) (by
      rw [Real.exp_neg] at w475049
      exact (mul_le_mul_of_nonneg_right w475049.le (Real.exp_pos _).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne'))
    (hc.w305471 w hw)
  obtain ⟨q', q0, w087246, w105579, w358612⟩ : ∃ q' : Ω, q' ≠ 0 ∧ β.1 q' ≤ 1 ∧ β.1 q' ≤ β.1 q ∧ w553964 (β.1 q') ≤ v918804 (v115716 β.1) q := by
    rcases le_total (β.1 q) 1 with h | h
    · exact ⟨q, hc.ne, h, le_rfl, le_max_right _ _⟩
    · exact ⟨1, one_ne_zero, by simp, by simpa, by simp [w094607, v918804]⟩
  obtain ⟨C, rfl⟩ := T.w537204.family L Ω F t₀ hB X
  obtain ⟨S₀, M₀, hM, -⟩ := T.w537204.w050415 L Ω F t₀ hB hg C β
  have w283160 := hb L Ω F t₀ hB C.X β S₀ M₀ hM.pre 2
  obtain ⟨S, M, P, μ, p1, p2, w042049, w182631, w682313, w734003⟩ := h1 L Ω F t₀ hB C.X β hg
    (.range fun j : Fin (dim (w236986 Ω F) 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (by
      rintro _ ⟨j, rfl⟩
      have := (sc 2 (by simp)).1 j
      dsimp only
      split_ifs
      · exact this
      · exact mul_smul q' κ (G 2 j) ▸ w283160.2.2.1 (w872667 w087246 (w173369 this))) (Set.finite_range _) η hη
  have c0 : μ * κ ^ 4 ≠ 0 := mul_ne_zero p2 (pow_ne_zero _ w450000)
  have c1 : w553964 (β.1 (μ * κ ^ 4)) = w553964 (β.1 μ) + 4 * w553964 (β.1 κ) := by
    rw [map_mul, map_pow, w309752 ((map_ne_zero _).mpr p2) (pow_ne_zero _ w091031), w814998]
    rfl
  have d1 := h3 L Ω F t₀ hB C.X β hg s b w751357 r u ξ S M P (θ + w553964 (β.1 (μ * κ ^ 4)))
    (by linarith [w702372 μ p2 w042049, w702372 κ w450000 w303567]) p1 hξ fun φ hφ a => by
    have := hc.op _ (h5 Ω F C.X β.1 _ ν G q q' κ μ φ w303567 w042049 w105579 sc (w283160.2.2.2 30) ⟨hφ.1, hφ.2.1⟩ (w734003 φ hφ)) a
    have c2 : (0 : ℝ) < β.1 (μ * κ ^ 4) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0))
    rw [← hξ a _ (Submodule.smul_mem _ _ hφ.1), map_smul, smul_eq_mul, map_mul, NNReal.coe_mul] at this
    rwa [Real.exp_add, w553964, Real.exp_neg, Real.exp_log c2, le_mul_inv_iff₀ c2, mul_comm]
  have d2 := h2 L Ω F t₀ hB C.X β S M p1.model.pre P p1 _ (G 2) (fun j => if ν ≤ j then κ else q' * κ) κ w450000 w303567
    (fun j => ⟨by split_ifs <;> simp [w450000, q0], by split_ifs <;> simp [w303567, mul_le_one' w087246 w303567], w682313 ⟨j, rfl⟩⟩)
    (sc 2 (by simp)).2
  have d3 : ∀ j : Fin (dim (w236986 Ω F) 2), w553964 (β.1 (if ν ≤ j then κ else q' * κ)) =
      w553964 (β.1 κ) + if j < ν then w553964 (β.1 q') else 0 := fun j => by
    by_cases h : ν ≤ j
    · rw [if_pos h, if_neg h.not_gt, add_zero]
    · rw [if_neg h, if_pos (not_le.mp h), map_mul, w309752 ((map_ne_zero _).mpr q0) w091031, add_comm]
  have w485701 : ((Finset.univ.filter fun j : Fin (dim (w236986 Ω F) 2) => j < ν).card : ℝ) ≤ ν := by
    exact_mod_cast (Finset.card_le_card_of_injOn (t := Finset.range ν) Fin.val (fun j hj => by simpa using hj)
      Fin.val_injective.injOn).trans_eq (Finset.card_range ν)
  have w531433 : (dim (w236986 Ω F) 2 : ℝ) = 3 * γ := by
    rw [dim, Nat.cast_mul, Nat.cast_sub (show 1 ≤ w236986 Ω F by omega), hγ]
    norm_num
  simp only [d3, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, w531433] at d2
  refine ⟨S, M, P, p1, ?_⟩
  have w644158 := mul_le_mul w485701 w358612 (w702372 q' q0 w087246) (Nat.cast_nonneg ν)
  rw [show (2 * w236986 Ω F - 2 : ℝ) = 2 * γ by linarith, ← hγ, e1]
  nlinarith [mul_le_mul_of_nonneg_left d1 (show 0 ≤ γ by linarith), mul_le_mul_of_nonneg_left w824431 (show 0 ≤ γ by linarith),
    mul_le_mul_of_nonneg_left w182631 (show 0 ≤ γ by linarith)]

end w439130.w893729.Loc

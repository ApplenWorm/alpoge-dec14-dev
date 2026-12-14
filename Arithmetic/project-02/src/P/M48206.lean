import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w999670

theorem w927729 (F : Type) [Field F] [NumberField F] (h : finrank ℚ F = 1) :
    NumberField.discr F = 1 := by
  have hb : (⊥ : Subalgebra ℚ F) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  let f : ℚ ≃ₐ[ℚ] F :=
    ((Algebra.botEquiv ℚ F).symm.trans (Subalgebra.equivOfEq _ _ hb)).trans Subalgebra.topEquiv
  rw [← NumberField.discr_eq_discr_of_algEquiv ℚ f, Rat.numberField_discr]

theorem w564298 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs h
  exact_mod_cast this

theorem w077038 (u : ℚ) (n : ℕ) (hn : 0 < n) :
    logHeight₁ u - 2 * Real.log 2 - logHeight₁ (3 : ℚ) ≤
      logHeight₁ ((u - 3) ^ n + 1) := by
  have hw : totalWeight ℚ = 1 := by rw [totalWeight_eq_finrank, Module.finrank_self]
  have h1 := logHeight₁_add_le (u - 3) (3 : ℚ)
  have h2 := logHeight₁_sub_le ((u - 3) ^ n + 1) (1 : ℚ)
  rw [sub_add_cancel] at h1
  rw [add_sub_cancel_right, logHeight₁_pow, logHeight₁_one] at h2
  rw [hw] at h1 h2
  have h0 := zero_le_logHeight₁ (u - 3)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h1 h2
  nlinarith

theorem w286298 (u : ℚ) (n : ℕ) (h : IsSquare u.den) :
    IsSquare ((u - 3) ^ n + 1).den := by
  have : ((u - 3) ^ n + 1).den = u.den ^ n := by
    rw [show ((u - 3) ^ n + 1 : ℚ) = (u - 3) ^ n + ((1 : ℤ) : ℚ) by simp, Rat.add_intCast_den,
      Rat.den_pow, Rat.sub_ofNat_den]
  rw [this]
  exact h.pow n

end w999670

theorem w232546 : w352496 := by
  intro hb w954294 g r hg hr β hβ α B hF
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨s, hs⟩ := w954294 n r α β B hn hF
  set β' := max β 0 with hβ'
  have w803585 : β' < 1 := max_lt hβ one_pos
  have w512833 : 0 ≤ β' := le_max_right _ _
  set T := (2 * |s| + 2) / (1 - β') with hT
  have w404670 : 0 ≤ T := div_nonneg (by positivity) (by linarith)
  obtain ⟨⟨u, v, w573381, huv, hsq, hM⟩, -⟩ :=
    hb.w414086 (T + 1 + 2 * Real.log 2 + logHeight₁ (3 : ℚ))
  set z : ℚ := (u - 3) ^ n + 1 with hz
  have w147078 : T + 1 ≤ logHeight₁ z := by
    have := w999670.w077038 u n hn
    linarith
  have w333658 : z ≠ 0 := by
    intro h0
    rw [h0, logHeight₁_zero] at w147078
    linarith
  obtain ⟨F, _, _, θ, hθ, hgen, w795580, w774704⟩ := hb.w979788 z 2 two_pos
  have w965683 : θ ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hθ
    exact w333658 (by exact_mod_cast hθ.symm)
  have key := hs F (u : F) (v : F) θ (w795580.trans hr) (by exact_mod_cast w573381) w965683
    (by exact_mod_cast congrArg (fun q : ℚ => (q : F)) huv)
    (by rw [hθ, hz]; simp [v248312, map_ofNat])
  have hd := w999670.w564298 F
  have w036682 : logHeight₁ θ ≤ β' * Real.log |(NumberField.discr F : ℝ)| + s :=
    key.trans (by gcongr; exact le_max_left _ _)
  have hTm : T * (1 - β') = 2 * |s| + 2 := div_mul_cancel₀ _ (by linarith)
  have hs1 : s ≤ |s| := le_abs_self s
  have w110546 : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases (show finrank ℚ F = 1 ∨ finrank ℚ F = 2 by omega) with h1 | h2
  · rw [w999670.w927729 F h1] at w036682
    rw [h1] at w774704
    simp only [Int.cast_one, abs_one, Real.log_one, mul_zero, zero_add] at w036682
    push_cast at w774704
    nlinarith
  · have hq := hb.w015170 F θ z hgen hθ (w999670.w286298 u n hsq) h2
    rw [h2] at w774704
    push_cast at w774704
    have h3 : β' * Real.log |(NumberField.discr F : ℝ)| ≤ β' * (logHeight₁ z + 2) :=
      mul_le_mul_of_nonneg_left hq w512833
    have h4 : (1 - β') * (T + 1) ≤ (1 - β') * logHeight₁ z :=
      mul_le_mul_of_nonneg_left w147078 (by linarith)
    nlinarith [abs_nonneg s]

end w439130.w705092.w113691

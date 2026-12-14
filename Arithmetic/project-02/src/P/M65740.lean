import P.M09808
import P.M67043

namespace w439130.w902588.Pair

open Module w228265

theorem w619039 : w755339 := by
  intro hL hS hB hO k F F' _ _ _ _ _ _ _ X X' g U w513829 c hc w715732 w850987
  obtain ⟨w295084, w168782⟩ := w513829.w236986
  have hUf : FiniteDimensional k U := w730255 hL w513829
  have w716797 : FiniteDimensional k (U ^ 100 : Submodule k (F × F')) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hUf).pow 100)
  have hinj : ∀ V ≤ U, finrank k (V.map (LinearMap.fst k F F')) = finrank k V ∧
      finrank k (V.map (LinearMap.snd k F F')) = finrank k V := by
    intro V hV
    have : FiniteDimensional k V := Submodule.finiteDimensional_of_le hV
    have h1 := w433295 (LinearMap.fst k F F') V
    have h2 := w433295 (LinearMap.snd k F F') V
    have e1 : (LinearMap.ker (LinearMap.fst k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact w513829.inj u (hV hu2) (Or.inl hu1)
    have e2 : (LinearMap.ker (LinearMap.snd k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact w513829.inj u (hV hu2) (Or.inr hu1)
    rw [e1, finrank_bot] at h1
    rw [e2, finrank_bot] at h2
    omega
  obtain ⟨w721042, w315701⟩ := hinj U le_rfl
  have w399561 : U.map (LinearMap.fst k F F') ≤ X.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (w513829.le hu).1
  have w400025 : U.map (LinearMap.snd k F F') ≤ X'.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (w513829.le hu).2
  obtain ⟨E, hE, w836071, w710680⟩ := hB k F X (U.map (LinearMap.fst k F F')) c w399561
    (by rw [w295084, w721042]; omega) (by rw [w295084]; omega)
  obtain ⟨E', w745764, w347784, w828940⟩ := hB k F' X' (U.map (LinearMap.snd k F F')) c w400025
    (by rw [w168782, w315701]; omega) (by rw [w168782]; omega)
  have h1 := hO k F X (U.map (LinearMap.fst k F F')) (U.map (LinearMap.fst k F F')) c E w399561 le_rfl
    (by rw [w295084, w721042]; omega) (by rw [w295084]; omega) hE (by rw [w721042]; omega) w836071 w710680
  rw [show U.map (LinearMap.fst k F F') ^ 95 * U.map (LinearMap.fst k F F') ^ 5 =
      (U ^ 100).map (LinearMap.fst k F F') by rw [w372323, ← pow_add], w295084] at h1
  obtain ⟨a, ha⟩ : ∃ a, finrank k U = 2 * g + 1 + a := ⟨finrank k U - (2 * g + 1), by omega⟩
  obtain ⟨V, hVU, E₁, hV, w371426, w191803, w200317⟩ := v478784 hS a U ((2 : ℤ) • X.K + 0) E' w513829 ha w399561 w745764
  have hV2 := (hinj V hVU).2
  have h2 := hO k F' X' (U.map (LinearMap.snd k F F')) (V.map (LinearMap.snd k F F')) c E' w400025
    (Submodule.map_mono hVU) (by rw [w168782, w315701]; omega) (by rw [w168782]; omega) w200317
    (by rw [hV2]; omega) w347784 w828940
  rw [← w058335, ← w058335, ← w052375, w168782] at h2
  have hT : (V ^ 95 * U ^ 5 : Submodule k (F × F')) ≤ U ^ 100 := by
    rw [show U ^ 100 = U ^ 95 * U ^ 5 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hVU 95) le_rfl
  have h3 : ((V ^ 95 * U ^ 5 : Submodule k (F × F')).map (LinearMap.fst k F F')) ≤
      w169090 k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0)) := by
    rw [w001941, w372323, w372323]
    refine (mul_le_mul' ?_ ?_).trans (w391472 hL _ _)
    · exact (pow_le_pow_left' w191803 95).trans (w535670 hL E₁ 95)
    · exact (pow_le_pow_left' w399561 5).trans (w535670 hL _ 5)
  have : FiniteDimensional k (w169090 k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))) :=
    hL.w581873 k F _
  have h4 := Submodule.finrank_mono h3
  have h5 := w123271 hL (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))
  have w911673 := w664746 (LinearMap.fst k F F') hT
  have : FiniteDimensional k (V ^ 95 * U ^ 5 : Submodule k (F × F')) :=
    Submodule.finiteDimensional_of_le hT
  have h7 := Submodule.finrank_map_le (LinearMap.snd k F F') (V ^ 95 * U ^ 5 : Submodule k (F × F'))
  have h0 : (0 : v211053 k F).v957260 = 0 := Finsupp.sum_zero_index
  simp only [v211053.w763942, v211053.w276862, h0, hL.w350606 k F X, w295084, le_max_iff] at h5 w371426
  push_cast at *
  omega

end w439130.w902588.Pair

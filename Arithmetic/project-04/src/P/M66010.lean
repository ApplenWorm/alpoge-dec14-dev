module
public import P.M39924
public import P.M78478
public import P.M73005
public import P.M19178
public import P.M02651
public import P.M93842

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField

theorem w996765 : w813638 := by
  intro F L _ _ _ _ _ l w w204204 hl hdisc hw
  obtain ⟨P, w464893, w092302⟩ := w138119 hl hdisc
  obtain ⟨a, w745873⟩ := w716639 hl w hw w204204 P w464893
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' F
  have w472461 : w698702 P (π : F) = 1 := by
    simp [w698702, hπ]
  have key := w945208 a w P w745873 (π : F)
  rw [w472461, mul_one] at key
  have w865760 := w330529 w
  have w392499 : ¬ (w191320 (F := ℚ) w : ℤ) ∣ w698702 w (a π) := by
    rintro ⟨m, hm⟩
    have hpos : (0 : ℤ) < w191320 (F := ℚ) w := by exact_mod_cast w865760
    have h1 : (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m = 1 := by
      rw [hm] at key
      have : (w191320 (F := ℚ) w : ℤ) * 1 =
          (w191320 (F := ℚ) w : ℤ) * ((P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m) := by
        linear_combination key
      exact (mul_left_cancel₀ hpos.ne' this).symm
    have h2 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    omega
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
  have hwv : w387988.w262961 w v := rfl
  obtain ⟨σ, hσ, w713276⟩ := w387988.w475064 hwv (a π) w392499
  exact ⟨σ, a, hσ, fun h => w713276 (RingHom.congr_fun h π)⟩

end w387988.v622112

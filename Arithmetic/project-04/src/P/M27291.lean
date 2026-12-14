module
public import P.M66912
public import P.M25666
public import P.M71939

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w691235
    (w144036 : w341627) (w445303 : w032589) (w638893 : w964972) (w328628 : w786731)
    (w350212 : w039463) (w149453 : w198060) (w725057 : w871048) (w513829 : w207341)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    (hj : 0 ≤ w698702 v (w420111 W)) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
      w.valuation L (((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by
  set e₀ : Fin 2 → ZMod p := ![1, 0] with he₀
  set e₁ : Fin 2 → ZMod p := ![0, 1] with he₁
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h₀ : e₀ ≠ 0 := fun h => h1 (by simpa [he₀] using congrFun h 0)
  have h₁ : e₁ ≠ 0 := fun h => h1 (by simpa [he₁] using congrFun h 1)
  have h₀₁ : e₀ ≠ e₁ := fun h => h1 (by simpa [he₀, he₁] using congrFun h 0)
  have w139733 : e₀ ≠ -e₁ := fun h => h1 (by simpa [he₀, he₁] using congrFun h 0)
  set X : (Fin 2 → ZMod p) → L := fun a => (P.e a).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have hD0 : w.valuation L D ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (pow_ne_zero _ ((map_ne_zero _).2 hΔ))
  by_contra w713276
  push Not at w713276
  have hlt : ∀ a, a ≠ 0 → w.valuation L (X a ^ 12) < w.valuation L D := by
    intro a ha
    have h := lt_of_le_of_ne (w008520 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp
      hζ P hwv w626395 hj a ha) (w713276 a ha)
    rw [map_div₀] at h
    calc w.valuation L (X a ^ 12)
        = w.valuation L (X a ^ 12) / w.valuation L D * w.valuation L D := by
          rw [div_mul_cancel₀ _ hD0]
      _ < 1 * w.valuation L D := mul_lt_mul_of_pos_right h (zero_lt_iff.2 hD0)
      _ = w.valuation L D := one_mul _
  have hU := w040711 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp hζ P hwv w626395 hj
    e₀ e₁ h₀ h₁ h₀₁ w139733
  have hsub : (P.e e₀).xRep 0 - (P.e e₁).xRep 0 = X e₀ - X e₁ := by
    simp only [hX]; ring
  rw [hsub, map_div₀, div_eq_one_iff_eq hD0] at hU
  have hmax := Valuation.map_sub (w.valuation L) (X e₀) (X e₁)
  rw [map_pow] at hU
  rcases le_total (w.valuation L (X e₀)) (w.valuation L (X e₁)) with h | h
  · rw [max_eq_right h] at hmax
    have := pow_le_pow_left' hmax 12
    rw [hU, ← map_pow] at this
    exact absurd (hlt e₁ h₁) (not_lt.2 this)
  · rw [max_eq_left h] at hmax
    have := pow_le_pow_left' hmax 12
    rw [hU, ← map_pow] at this
    exact absurd (hlt e₀ h₀) (not_lt.2 this)

end w387988

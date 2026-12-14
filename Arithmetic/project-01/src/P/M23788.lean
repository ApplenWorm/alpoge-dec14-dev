import P.M36082
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open w439130.V PowerSeries

namespace w439130.w733592.w977071

variable {K E : Type} [Field K] [Field E]

private def w423568 (z : v294081 K E) : Subring (LaurentSeries K) :=
  (z.A.comap (constantCoeff : PowerSeries K →+* K)).map (HahnSeries.ofPowerSeries ℤ K)

private def w881938 (z : v294081 K E) : w423568 z →+* E :=
  (z.φ.comp ((constantCoeff : PowerSeries K →+* K).restrict _ z.A fun _ h => h)).comp
    (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm.toRingHom

private def w476626 (z : v294081 K E) : v294081 (LaurentSeries K) E :=
  ⟨w423568 z, w881938 z⟩

private theorem w787708 (z : v294081 K E) (p : PowerSeries K)
    (hp : constantCoeff p ∈ z.A) :
    (p : LaurentSeries K) ∈ (w476626 z).A ∧
      (w476626 z).val (p : LaurentSeries K) = z.val (constantCoeff p) := by
  have hmem : HahnSeries.ofPowerSeries ℤ K p ∈ (w476626 z).A :=
    Subring.mem_map.2 ⟨p, hp, rfl⟩
  refine ⟨hmem, ?_⟩
  have hsymm : (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm ⟨_, hmem⟩ = ⟨p, hp⟩ := by
    apply (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).injective
    ext
    simp
  simp only [v294081.val, hmem, hp, ↓reduceDIte]
  change w881938 z ⟨_, hmem⟩ = _
  simp only [w881938, RingHom.comp_apply]
  congr 1
  ext
  exact congrArg (fun q => constantCoeff (Subtype.val q)) hsymm

private theorem v767216 (z : v294081 K E) : z.val 0 = 0 := by
  simp only [v294081.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

private theorem v860383 (p : PowerSeries K) (h : constantCoeff p ≠ 0) :
    (p : LaurentSeries K)⁻¹ = ((p⁻¹ : PowerSeries K) : LaurentSeries K) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, PowerSeries.inv_mul_cancel p h, map_one]

private theorem w743031 (z : v294081 K E) (hz : w399005 z) (p : PowerSeries K) :
    (p : LaurentSeries K) ∈ (w476626 z).A ∨
      ((p : LaurentSeries K)⁻¹ ∈ (w476626 z).A ∧
        (w476626 z).val (p : LaurentSeries K)⁻¹ = 0) := by
  by_cases hA : constantCoeff p ∈ z.A
  · exact Or.inl (w787708 z p hA).1
  obtain ⟨h, h0⟩ := (hz (constantCoeff p)).resolve_left hA
  have hc : constantCoeff p ≠ 0 := by
    rintro hc
    rw [hc] at hA
    exact hA z.A.zero_mem
  have hinv : constantCoeff p⁻¹ ∈ z.A := by rwa [PowerSeries.constantCoeff_inv]
  right
  rw [v860383 p hc]
  refine ⟨(w787708 z _ hinv).1, ?_⟩
  rw [(w787708 z _ hinv).2, PowerSeries.constantCoeff_inv, h0]

theorem w822469 (z : v294081 K E) (hz : w399005 z) :
    ∃ z' : v294081 (LaurentSeries K) E, w399005 z' ∧ ∀ p : PowerSeries K,
      PowerSeries.constantCoeff p ∈ z.A →
      (p : LaurentSeries K) ∈ z'.A ∧
        z'.val (p : LaurentSeries K) = z.val (PowerSeries.constantCoeff p) := by
  refine ⟨w476626 z, fun x => ?_, fun p hp => w787708 z p hp⟩
  rcases ValuationRing.isInteger_or_isInteger (PowerSeries K) x with ⟨p, rfl⟩ | ⟨q, hq⟩
  · exact w743031 z hz p
  by_cases w190203 : constantCoeff q = 0
  · have hmem : constantCoeff q ∈ z.A := by
      rw [w190203]
      exact z.A.zero_mem
    right
    rw [← hq]
    refine ⟨(w787708 z q hmem).1, ?_⟩
    rw [LaurentSeries.coe_algebraMap, (w787708 z q hmem).2, w190203, v767216]
  · have hx : x = ((q⁻¹ : PowerSeries K) : LaurentSeries K) := by
      rw [← inv_inv x, ← hq]
      exact v860383 q w190203
    rw [hx]
    exact w743031 z hz _

end w439130.w733592.w977071

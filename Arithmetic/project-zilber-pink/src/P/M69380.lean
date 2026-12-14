import Mathlib
import P.M39309
import P.M52327
import P.M94408
import P.M72305
import P.M29465
import P.M59705

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w046542

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem w038945 (w702372 : algebraicClosure ℚ ℂ) :
    (w733392.w651222 w702372).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) =
      w733392.w651222 (algebraMap (algebraicClosure ℚ ℂ) ℂ w702372) := by
  ext <;> simp [w733392.w651222, w733392.v150566]

theorem w969684 : w099071.G.w404306 := by
  intro l L hl hc w N hN hw L' hL'
  obtain ⟨w702372, rfl⟩ : ∃ w702372 : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) ℂ w702372 = l :=
    ⟨⟨l, mem_algebraicClosure_iff.2 hl⟩, rfl⟩
  set ι := algebraMap (algebraicClosure ℚ ℂ) ℂ with w517149
  obtain ⟨m, w942979, w663492⟩ := w733392.C.w082847 (algebraicClosure ℚ ℂ) ℂ ι w702372
  have hfin := w958474 (ι w702372) L hc w N hN hw
  have w404670 : ∃ w744651 : (w733392.w651222 w702372).toAffine.Point, m w744651 = w474454 L (ι w702372) w := by
    cases hT : w474454 L (ι w702372) w with
    | zero => exact ⟨0, map_zero m⟩
    | some x y h =>
      have w472461 : addOrderOf (Point.some x y h : (w733392.w651222 (ι w702372)).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := w733392.w556726.w755078 (ι w702372) hl x y h w472461
      obtain ⟨x0, rfl⟩ : ∃ x0 : algebraicClosure ℚ ℂ, ι x0 = x :=
        ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
      obtain ⟨w253539, rfl⟩ : ∃ w253539 : algebraicClosure ℚ ℂ, ι w253539 = y :=
        ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
      have h0 : (w733392.w651222 w702372).toAffine.Nonsingular x0 w253539 := by
        refine (WeierstrassCurve.Affine.map_nonsingular (w733392.w651222 w702372).toAffine ι.injective x0 w253539).1 ?_
        convert h using 2
        exact w038945 w702372
      obtain ⟨h', e⟩ := w663492 x0 w253539 h0
      exact ⟨_, e⟩
  obtain ⟨w744651, w404670⟩ := w404670
  have w494229 : IsOfFinAddOrder w744651 := by
    rw [← addOrderOf_pos_iff, ← addOrderOf_injective m w942979, w404670, addOrderOf_pos_iff]
    exact hfin
  have : Finite (AddSubgroup.zmultiples w744651) := w494229.finite_zmultiples
  have w573381 := (w733392.F.w984203 (algebraicClosure ℚ ℂ) ℂ ι w702372 m w663492
    (AddSubgroup.zmultiples w744651)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, w404670] at w573381
  have w734074 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := w733392.w556726.w648934 (ι w702372) L L' hc w734074
  rw [w374214 (ι w702372) L L' hc w hL'] at h1
  have w117693 : w733392.w556726.w069397 L' (w733392.v150566 (ι w702372)) = (w733392.g w702372 (AddSubgroup.zmultiples w744651)).map ι := by
    rw [h1]
    convert w573381 using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) w117693
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) w117693
  simp only [coeff_map, (w093421 L' _).1, (w093421 L' _).2] at c1 c0
  have ha : w733392.v150566 (ι w702372) = ι (w733392.v150566 w702372) := by simp [w733392.v150566]
  rw [ha] at c1 c0
  set w087246 := (w733392.g w702372 (AddSubgroup.zmultiples w744651)).coeff 1
  set q0 := (w733392.g w702372 (AddSubgroup.zmultiples w744651)).coeff 0
  have hg2 : L'.g₂ = ι (4 * (w733392.v150566 w702372 ^ 2 / 3 - w087246)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι (4 * (w733392.v150566 w702372 ^ 3 / 27 - 4 * (w733392.v150566 w702372 ^ 2 / 3 - w087246) * w733392.v150566 w702372 / 12 - q0)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c0 + (4 * ι (w733392.v150566 w702372) / 3) * c1
  have hK : ∀ q : algebraicClosure ℚ ℂ, IsAlgebraic ℚ (ι q) := fun q =>
    mem_algebraicClosure_iff.1 (by rw [w517149, IntermediateField.algebraMap_apply]; exact q.2)
  rw [hg2, hg3]
  exact ⟨hK _, hK _⟩

end

end w099071.G.w046542

namespace w099071.G

theorem w768165 : w404306 := w046542.w969684

theorem w337462 : w979360 := ⟨w186251, w526063, w768165⟩

end w099071.G

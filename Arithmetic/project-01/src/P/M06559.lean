import Mathlib
import P.M18978
import P.M14070
import P.M87864
import P.M94408

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w978787

open WeierstrassCurve.Affine

noncomputable section

theorem v412612 (w352017 w926680 : WeierstrassCurve.Affine ℂ) (e : w352017 = w926680) :
    ∃ m : w352017.Point →+ w926680.Point, Function.Injective m ∧
      ∀ (x y : ℂ) (h : w352017.Nonsingular x y), ∃ h' : w926680.Nonsingular x y,
        m (.some x y h) = .some x y h' := by
  subst e
  exact ⟨AddMonoidHom.id _, Function.injective_id, fun x y h => ⟨h, rfl⟩⟩

theorem w103403 (a b : ℂ) (e : a = b) (x y : ℂ) (h : (w733392.w651222 a).toAffine.Nonsingular x y) :
    ∃ h' : (w733392.w651222 b).toAffine.Nonsingular x y,
      cast (congrArg (fun m : ℂ => (w733392.w651222 m).toAffine.Point) e) (Point.some x y h) =
        Point.some x y h' := by
  subst e
  exact ⟨h, rfl⟩

theorem w305024 (F : IntermediateField ℚ ℂ) (l : F) :
    ((w733392.w651222 l).toAffine⁄ℂ) = (w733392.w651222 (l : ℂ)).toAffine := by
  ext <;> simp [w733392.w651222, w733392.v150566, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem v688444 (F : IntermediateField ℚ ℂ) (ι : AlgebraicClosure F →ₐ[F] ℂ) (z : ℂ)
    (hz : IsAlgebraic F z) : ∃ z0 : AlgebraicClosure F, ι z0 = z := by
  have hi : IsIntegral F z := hz.isIntegral
  set f := (minpoly F z).map (algebraMap F (AlgebraicClosure F)) with hf
  have hs : f.Splits := IsAlgClosed.splits f
  have w029106 : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hr : (f.map (ι : AlgebraicClosure F →+* ℂ)).IsRoot z := by
    rw [hf, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  obtain ⟨z0, w333658⟩ := hs.mem_range_of_isRoot w029106 hr
  exact ⟨z0, w333658⟩

theorem w995339 {W : WeierstrassCurve.Affine ℂ} {x y x' y' : ℂ} (hx : x = x') (hy : y = y')
    (h : W.Nonsingular x y) : ∃ h' : W.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, rfl⟩

theorem w592598 : w099071.G.v511044 := by
  intro F hF l _ _ T N hN hT hstab
  classical
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hE := w305024 F l
  obtain ⟨w066881, w059171, w086756⟩ := v412612 _ _ hE
  let m : w733392.w300491 (w733392.w651222 l) →+ (w733392.w651222 (l : ℂ)).toAffine.Point :=
    w066881.comp (Point.map (W' := (w733392.w651222 l).toAffine) ι)
  have hmi : Function.Injective m := w059171.comp (Point.map_injective _)
  have hms : ∀ (x0 w253539 : AlgebraicClosure F)
      (h : ((w733392.w651222 l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 w253539),
      ∃ h', m (.some x0 w253539 h) = .some (ι x0) (ι w253539) h' := by
    intro x0 w253539 h
    obtain ⟨h', e⟩ := w086756 _ _ ((WeierstrassCurve.Affine.baseChange_nonsingular
      (W := (w733392.w651222 l).toAffine) ι.injective x0 w253539).mpr h)
    exact ⟨h', by
      show w066881 (Point.map ι (.some x0 w253539 h)) = _
      rw [Point.map_some]
      exact e⟩
  rcases T with _ | ⟨x, y, hxy⟩
  · change addOrderOf (0 : (w733392.w651222 (l : ℂ)).toAffine.Point) = N at hT
    rw [addOrderOf_zero] at hT
    subst hT
    refine ⟨0, addOrderOf_zero, fun σ => ?_⟩
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  · have hl' : IsAlgebraic ℚ (l : ℂ) :=
      IsAlgebraic.algHom F.val (Algebra.IsAlgebraic.isAlgebraic l)
    have w472461 : addOrderOf (Point.some x y hxy : (w733392.w651222 (l : ℂ)).toAffine.Point) ≠ 0 := by
      rw [hT]; omega
    obtain ⟨hx, hy⟩ := w733392.w556726.w755078 (l : ℂ) hl' x y hxy w472461
    obtain ⟨x0, rfl⟩ := v688444 F ι x (hx.extendScalars (algebraMap ℚ F).injective)
    obtain ⟨w253539, rfl⟩ := v688444 F ι y (hy.extendScalars (algebraMap ℚ F).injective)
    have h0 : ((w733392.w651222 l).toAffine⁄(AlgebraicClosure F)).Nonsingular x0 w253539 :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (W := (w733392.w651222 l).toAffine)
        ι.injective x0 w253539).mp (hE ▸ hxy)
    obtain ⟨w918091, hm0⟩ := hms x0 w253539 h0
    have w459353 : m (.some x0 w253539 h0) = .some (ι x0) (ι w253539) hxy := hm0
    refine ⟨.some x0 w253539 h0, ?_, fun σ => ?_⟩
    · rw [← addOrderOf_injective m hmi, w459353, hT]
    · obtain ⟨τ, hτ⟩ := w099071.C.w383958 F (AlgebraicClosure F) ι (ι.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))
      have hF' : ∀ z ∈ F, (τ : ℂ →+* ℂ) z = z := fun z hz => by
        have := τ.commutes ⟨z, hz⟩
        simpa using this
      have hs := hstab (τ : ℂ →+* ℂ) hF'
      obtain ⟨h1, e1⟩ := w099071.G.w950571 (τ : ℂ →+* ℂ) (l : ℂ) (ι x0) (ι w253539) hxy
      obtain ⟨h2, e2⟩ := w103403 _ _ (hF' (l : ℂ) l.2) _ _ h1
      have hx' : (τ : ℂ →+* ℂ) (ι x0) = ι (σ x0) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g x0) hτ
        simpa using this
      have hy' : (τ : ℂ →+* ℂ) (ι w253539) = ι (σ w253539) := by
        have := congrArg (fun g : AlgebraicClosure F →ₐ[F] ℂ => g w253539) hτ
        simpa using this
      obtain ⟨h3, w694113⟩ := w995339 hx' hy' h2
      have hg0 : ((w733392.w651222 l).toAffine⁄(AlgebraicClosure F)).Nonsingular (σ x0) (σ w253539) :=
        (WeierstrassCurve.Affine.baseChange_nonsingular (W := (w733392.w651222 l).toAffine)
          (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).injective x0 w253539).mpr h0
      have w049917 : w733392.w670872 (w733392.w651222 l) σ (.some x0 w253539 h0) = .some (σ x0) (σ w253539) hg0 := rfl
      obtain ⟨h4, w033666⟩ := hms (σ x0) (σ w253539) hg0
      have w779677 : m (w733392.w670872 (w733392.w651222 l) σ (.some x0 w253539 h0)) =
          w099071.G.w199170 (τ : ℂ →+* ℂ) (l : ℂ) (hF' (l : ℂ) l.2) (.some (ι x0) (ι w253539) hxy) := by
        rw [w049917, w033666]
        unfold w099071.G.w199170
        rw [e1, e2, w694113]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨k, hmi ?_⟩
      rw [map_zsmul, w459353, hk, ← w779677]

end

end w099071.G.w978787

namespace w099071.G

theorem w028583 : w099071.G.v511044 := w099071.G.w978787.w592598

end w099071.G

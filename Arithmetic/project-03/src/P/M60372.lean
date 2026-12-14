import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

theorem w014274 {k R S T : Type} [CommRing k] [CommRing R] [CommRing S]
    [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T] (a : S →ₐ[k] T) (b : R →ₐ[k] S) :
    w756521 a ≫ w756521 b = w756521 (a.comp b) := by
  ext1
  simp [w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem w509270 {k Ω T : Type} [Field k] [Field Ω] [Algebra k Ω] [Ring T]
    [Algebra k T] {S : Set Ω} (a b : IntermediateField.adjoin k S →ₐ[k] T)
    (h : ∀ x (hx : x ∈ S), a ⟨x, IntermediateField.subset_adjoin k S hx⟩ =
      b ⟨x, IntermediateField.subset_adjoin k S hx⟩) : a = b := by
  ext ⟨x, hx⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c =>
    have e : (⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩ :
        IntermediateField.adjoin k S) = algebraMap k _ c := rfl
    rw [e, a.commutes, b.commutes]
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : IntermediateField.adjoin k S) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : IntermediateField.adjoin k S) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]
  | inv x hx ihx =>
    have e : (⟨x⁻¹, inv_mem hx⟩ : IntermediateField.adjoin k S) = (⟨x, hx⟩)⁻¹ := rfl
    rw [e]
    set z : IntermediateField.adjoin k S := ⟨x, hx⟩
    by_cases hz : z = 0
    · simp [hz]
    · have h1 : a z⁻¹ * a z = 1 := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
      have h2 : a z * b z⁻¹ = 1 := by rw [ihx, ← map_mul, mul_inv_cancel₀ hz, map_one]
      exact left_inv_eq_right_inv h1 h2

theorem w834679 : w635582 := by
  intro hU hT hC k _ G _ n hG hn
  classical
  rcases hC k G n hG with h | ⟨R, _, _, j, f, hj, hjn, hf, w329077, -⟩
  · exact h
  exfalso
  set K := IntermediateField.adjoin k (Set.range f) with hK
  let f' : R →ₐ[k] K :=
    f.codRestrict K.toSubalgebra (fun r => IntermediateField.subset_adjoin k _ ⟨r, rfl⟩)
  have hfin : Algebra.EssFiniteType k K := by
    obtain ⟨s, hs⟩ := hf.out
    refine IntermediateField.essFiniteType_iff.mpr ⟨s.image f, le_antisymm ?_ ?_⟩
    · rw [IntermediateField.adjoin_le_iff, Finset.coe_image]
      rintro _ ⟨r, -, rfl⟩
      exact IntermediateField.subset_adjoin k _ ⟨r, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, rfl⟩
      have hr : r ∈ Algebra.adjoin k (s : Set R) := by rw [hs]; trivial
      have h1 : f r ∈ (Algebra.adjoin k (s : Set R)).map f := ⟨r, hr, rfl⟩
      rw [AlgHom.map_adjoin, ← Finset.coe_image] at h1
      exact IntermediateField.algebra_adjoin_le_adjoin k _ h1
  have w385866 : ¬ Algebra.IsAlgebraic k K := by
    intro halg
    obtain ⟨r, hr⟩ := w329077
    have h1 := (halg.isAlgebraic (f' r)).algHom K.val
    have h2 : K.val (f' r) = algebraMap (RatFunc k) (v251379 k) RatFunc.X := hr
    rw [h2, isAlgebraic_algebraMap_iff (algebraMap (RatFunc k) (v251379 k)).injective] at h1
    exact RatFunc.transcendental_X h1
  have w197245 := mt (hU k K hfin) w385866
  simp only [not_forall] at w197245
  obtain ⟨s, hs1, x, hx⟩ := w197245
  set inc : K →ₐ[k] DualNumber K := TrivSqZeroExt.inlAlgHom k K K
  set Q := w756521 (s.comp f') ≫ j
  set P := w756521 (inc.comp f') ≫ j
  have w596599 : (TrivSqZeroExt.fstHom k K K).comp s = AlgHom.id k K := by
    exact AlgHom.ext fun y => hs1 y
  have w219339 : (TrivSqZeroExt.fstHom k K K).comp inc = AlgHom.id k K := by
    exact AlgHom.ext fun y => rfl
  have w146387 : w756521 (TrivSqZeroExt.fstHom k K K) ≫ Q = w756521 f' ≫ j := by
    rw [← Category.assoc, w014274, ← AlgHom.comp_assoc, w596599,
      AlgHom.id_comp]
  have hP1 : w756521 (TrivSqZeroExt.fstHom k K K) ≫ P = w756521 f' ≫ j := by
    rw [← Category.assoc, w014274, ← AlgHom.comp_assoc, w219339,
      AlgHom.id_comp]
  have w941284 : (n : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr hn
  have hv1 : w756521 (TrivSqZeroExt.fstHom k K K) ≫ (Q / P) = 1 := by
    rw [GrpObj.comp_div, w146387, hP1, div_self']
  have w865778 : (Q / P) ^ n = 1 := by
    rw [div_pow, ← MonObj.comp_pow, ← MonObj.comp_pow, hjn, MonObj.comp_one,
      MonObj.comp_one, div_self']
  have w573381 := hT k K G n (Q / P) w941284 hv1 w865778
  rw [div_eq_one] at w573381
  have : IsImmersion j.left := hj
  have hleft := congrArg (fun g => g.left) w573381
  simp only [Q, P, Over.comp_left, w756521, Over.homMk_left] at hleft
  have w633072 := congrArg CommRingCat.Hom.hom (Spec.map_injective (cancel_mono j.left |>.mp hleft))
  have hcomp : s.comp f' = inc.comp f' := AlgHom.coe_ringHom_injective w633072
  have w709060 : s = inc := by
    apply w509270
    rintro _ ⟨r, rfl⟩
    exact congrArg (fun g => g r) hcomp
  apply hx
  rw [w709060]
  rfl

end w439130.w611278.w732448

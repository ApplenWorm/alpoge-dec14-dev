import P.M29726
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.J
open IntermediateField Polynomial
noncomputable section

variable {F F' Ω : Type} [Field F] [Field F'] [Field Ω] [Algebra F Ω]

theorem w146653 (x : Ω) (hx : Transcendental F x) (c : F) (hc : c ≠ 0) (D : ℕ) :
    (F⟮algebraMap F Ω c * x ^ D⟯).relfinrank F⟮x⟯ = D := by
  let ψ : RatFunc F →ₐ[F] Ω := (F⟮x⟯).val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  have hX : ψ RatFunc.X = x := RatFunc.algEquivOfTranscendental_X x hx
  have hf : ψ (algebraMap F[X] (RatFunc F) (C c * X ^ D)) = algebraMap F Ω c * x ^ D := by
    rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, hX, ← ψ.commutes]
    rfl
  have := relfinrank_map_map F⟮algebraMap F[X] (RatFunc F) (C c * X ^ D)⟯ F⟮(RatFunc.X : RatFunc F)⟯ ψ
  rwa [adjoin_map, adjoin_map, Set.image_singleton, Set.image_singleton, hX, hf, RatFunc.adjoin_X, relfinrank_top_right,
    RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_C_mul_X_pow _ _ hc,
    natDegree_one, Nat.max_zero] at this

attribute [local instance] Polynomial.algebra in
open scoped RatFunc in
theorem w151979 [Algebra F F'] [Algebra F' Ω] [IsScalarTower F F' Ω] [Algebra.IsAlgebraic F F'] (x : Ω)
    (hx : Transcendental F' x) : (adjoin F {x}).relfinrank ((adjoin F' {x}).restrictScalars F) = Module.finrank F F' := by
  have h : adjoin F {x} ≤ (adjoin F' {x}).restrictScalars F := adjoin_le_iff.2 (subset_adjoin F' {x})
  rw [relfinrank_eq_finrank_of_le h, ← RatFunc.finrank_ratFunc_ratFunc F F']
  let j : RatFunc F' ≃+* extendScalars h := (RatFunc.algEquivOfTranscendental x hx).toRingEquiv
  refine (Algebra.finrank_eq_of_equiv_equiv (RatFunc.algEquivOfTranscendental x (hx.of_tower_top F)).toRingEquiv j
    (IsLocalization.ringHom_ext (nonZeroDivisors F[X]) (RingHom.ext fun P => Subtype.ext ?_))).symm
  show (RatFunc.algEquivOfTranscendental x (hx.of_tower_top F) (algebraMap F[X] _ P) : Ω) =
    RatFunc.algEquivOfTranscendental x hx (algebraMap (RatFunc F) (RatFunc F') (algebraMap F[X] _ P))
  rw [← IsScalarTower.algebraMap_apply, show algebraMap F[X] (RatFunc F') P =
    algebraMap F'[X] (RatFunc F') (P.map (algebraMap F F')) from rfl, RatFunc.algEquivOfTranscendental_apply,
    RatFunc.algEquivOfTranscendental_apply]
  simp

theorem w494693 {Φ Φ' : IntermediateField F Ω} (h : Φ ≤ Φ') {t : ℕ} (h1 : Algebra.trdeg F Φ = t)
    (h2 : Algebra.trdeg F Φ' = t) (x : Ω) (hx : Transcendental Φ' x) (c : Ω) (hc : c ∈ Φ') (h0 : c ≠ 0) (D : ℕ)
    (hD : 0 < D) : (Φ ⊔ F⟮c * x ^ D⟯).relfinrank (Φ' ⊔ F⟮x⟯) = D * Φ.relfinrank Φ' := by
  haveI : Algebra.IsAlgebraic Φ (extendScalars h) := trdeg_eq_zero_iff.1 (by
    have := C.w150186 h
    rw [h1, h2, add_comm] at this
    exact nonpos_iff_eq_zero.1 ((Cardinal.add_nat_le_add_nat_iff t).1 (by rw [zero_add, this])))
  have hy : Transcendental Φ' (c * x ^ D) := fun ha => hx <| IsAlgebraic.of_pow hD <| by
    have := (isAlgebraic_algebraMap (A := Ω) (⟨c, hc⟩ : Φ')).inv.mul ha
    rwa [show algebraMap Φ' Ω ⟨c, hc⟩ = c from rfl, inv_mul_cancel_left₀ h0] at this
  have hle : Φ' ⊔ F⟮c * x ^ D⟯ ≤ Φ' ⊔ F⟮x⟯ := sup_le le_sup_left (adjoin_simple_le_iff.2
    (mul_mem (le_sup_left (a := Φ') hc) (pow_mem (le_sup_right (a := Φ') (mem_adjoin_simple_self F x)) D)))
  rw [← relfinrank_mul_relfinrank (sup_le_sup_right h _) hle, mul_comm, relfinrank_eq_finrank_of_le h]
  simp only [← restrictScalars_adjoin_eq_sup]
  congr 1
  · exact w146653 x hx ⟨c, hc⟩ (fun e => h0 (congrArg Subtype.val e)) D
  · have hy' : Transcendental (extendScalars h) (c * x ^ D) := hy
    have := w151979 (F := Φ) _ hy'
    exact this

theorem w242273 [CharZero F] {ι : Type} [Finite ι] (w : ι → Ω) (hw : ∀ i, IsIntegral F (w i)) [Algebra F F'] [IsAlgClosed F']
    (s : Set (ι → F')) (hs : s.Finite)
    (h : ∀ φ : adjoin F (Set.range w) →ₐ[F] F', (fun i => φ ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩) ∈ s) :
    0 < Module.finrank F (adjoin F (Set.range w)) ∧ Module.finrank F (adjoin F (Set.range w)) ≤ s.ncard := by
  haveI : FiniteDimensional F (adjoin F (Set.range w)) := finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hw i)
  refine ⟨Module.finrank_pos, ?_⟩
  haveI := hs.to_subtype
  rw [← AlgHom.natCard_of_splits F _ F' fun _ => IsAlgClosed.splits _, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun φ => (⟨_, h φ⟩ : s)) fun φ ψ e => adjoin_algHom_ext F ?_
  rintro _ ⟨i, rfl⟩
  exact congrFun (congrArg Subtype.val e) i

end
end w955610.J

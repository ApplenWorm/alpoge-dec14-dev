import P.M31453

namespace w439130.v240138.w703599
open w563048.V IsLocalRing MvPolynomial IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem w151690 {σ : Type} {x : σ → L} (hx : ¬ AlgebraicIndependent K x) : ∃ G : MvPolynomial σ W,
    map (residue W) G ≠ 0 ∧ eval₂ ((algebraMap K L).comp W.subtype) x G = 0 := by
  classical
  rw [algebraicIndependent_iff] at hx
  push Not at hx
  obtain ⟨p, hp, p0⟩ := hx
  obtain ⟨m, hm, top⟩ := p.support.exists_max_image (fun m => W.valuation (p.coeff m)) (support_nonempty.2 p0)
  have a0 : p.coeff m ≠ 0 := mem_support_iff.1 hm
  have : C (p.coeff m)⁻¹ * p ∈ Set.range (map W.subtype) := by
    refine mem_range_map_iff_coeffs_subset.2 fun y hy => ?_
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hy
    refine ⟨⟨(C (p.coeff m)⁻¹ * p).coeff n, ?_⟩, rfl⟩
    rw [coeff_C_mul, ← W.valuation_le_one_iff, map_mul, map_inv₀,
      inv_mul_le_one₀ (zero_lt_iff.2 (by simpa using a0))]
    by_cases h : n ∈ p.support
    · exact top n h
    · simp [notMem_support_iff.1 h]
  obtain ⟨G, hG⟩ := this
  refine ⟨G, fun e => ?_, ?_⟩
  · have h1 := congrArg (fun q => q.coeff m) hG
    rw [coeff_C_mul, inv_mul_cancel₀ a0, coeff_map] at h1
    have h2 := congrArg (fun q => q.coeff m) e
    rw [coeff_map, show G.coeff m = 1 from Subtype.ext h1] at h2
    simp at h2
  · rw [← eval₂_map, hG, ← aeval_def, map_mul, hp, mul_zero]

theorem v207764 [Infinite (ResidueField W)] {σ : Type} {x : σ → L} (hx : ¬ AlgebraicIndependent K x) :
    ∃ c : σ → W, ∀ U, w652623 W U → ∃ i, 1 ≤ U.valuation (x i - algebraMap K L (c i)) := by
  obtain ⟨G, w400965, hG⟩ := w151690 (W := W) hx
  have : ∃ z, eval z (map (residue W) G) ≠ 0 := by
    by_contra! h
    exact w400965 (MvPolynomial.funext fun z => by rw [h, map_zero])
  obtain ⟨z, hz⟩ := this
  choose c hc using fun i => residue_surjective (z i)
  have u : IsUnit (eval c G) := by
    rw [← residue_ne_zero_iff_isUnit, ← eval₂_id, eval₂_comp_left]
    rwa [← eval₂_eq_eval_map, ← funext hc] at hz
  refine ⟨c, fun U hU => by_contra fun h => ?_⟩
  push Not at h
  let ι : W →+* U := ((algebraMap K L).comp W.subtype).codRestrict U fun a => (hU a).2 a.2
  have m : ∀ i, x i ∈ U := fun i => by
    simpa using U.add_mem _ _ ((U.valuation_le_one_iff _).1 (h i).le) ((hU _).2 (c i).2)
  have z : eval₂ ι (fun i => ⟨x i, m i⟩) G = 0 := by
    apply U.subtype_injective
    rw [eval₂_comp_left, map_zero]
    exact hG
  have e : (residue U ∘ fun i => ⟨x i, m i⟩) = ((residue U).comp ι) ∘ c := funext fun i => by
    rw [Function.comp_apply, Function.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      U.valuation_lt_one_iff]
    exact h i
  have := congrArg (residue U) z
  rw [eval₂_comp_left, e, map_zero] at this
  refine (u.map ((residue U).comp ι)).ne_zero ?_
  rw [← eval₂_id, eval₂_comp_left]
  exact this

theorem v616128 [IsAlgClosed K] [w523590 K L] (x y : L) : ¬ AlgebraicIndependent K ![x, y] := fun h => by
  have := w275895 (h.transcendental 0)
  have t := h.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  rw [Set.image_singleton, ← IntermediateField.transcendental_adjoin_iff] at t
  exact t (Algebra.IsAlgebraic.isAlgebraic _)

end w439130.v240138.w703599

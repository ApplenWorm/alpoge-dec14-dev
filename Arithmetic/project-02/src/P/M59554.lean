import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

theorem w171333 {L K : Type} [Field L] [Field K] [Algebra L K] (X : v827334 L K)
    (b : Fin (X.M + 1)) : IsNoetherianRing (X.w667821 b) := by
  classical
  apply isNoetherianRing_of_fg
  have h : Set.range (fun i => X.x i / X.x b) =
      ((Finset.univ.image fun i => X.x i / X.x b : Finset K) : Set K) := by
    simp
  unfold v827334.w667821
  rw [h]
  exact Subalgebra.fg_adjoin_finset _

theorem w278675 {L K : Type} [Field L] [Field K] [Algebra L K] (X : v827334 L K)
    (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.w667821 b)) (O : ValuationSubring K)
    (hO : (O : Set K) = X.w461946 b q) : IsNoetherianRing O := by
  have := w171333 X b
  have hmem : ∀ y ∈ X.w461946 b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  have w003287 : ∀ a ∈ X.w667821 b, a ∈ O := fun a ha => hmem a (w784135 q ha)
  let f : X.w667821 b →+* O :=
    { toFun := fun a => ⟨a, w003287 a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine isNoetherianRing_iff.2 ⟨fun I => ?_⟩
  have hI : I = Ideal.map f (Ideal.comap f I) := by
    refine le_antisymm (fun a ha => ?_) Ideal.map_comap_le
    have w158765 : (a : K) ∈ X.w461946 b q := by rw [← hO]; exact a.2
    obtain ⟨s, hs, hsa⟩ := w158765
    let c : X.w667821 b := ⟨(s : K) * a, hsa⟩
    have hfc : f c = f s * a := rfl
    have hc : c ∈ Ideal.comap f I := by
      rw [Ideal.mem_comap, hfc]; exact Ideal.mul_mem_left I _ ha
    have hinv : (s : K)⁻¹ ∈ O := hmem _ (w085385 hs)
    have hs0 : (s : K) ≠ 0 := w475423 hs
    have ha' : a = (⟨(s : K)⁻¹, hinv⟩ : O) * f c := by
      apply Subtype.ext
      change (a : K) = (s : K)⁻¹ * ((s : K) * a)
      rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [ha']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hc)
  rw [hI]
  exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap f I)) f

theorem w245807 : v342224 := by
  intro L K _ _ _ X O ⟨w713276, b, q, hO⟩
  have hmem : ∀ y ∈ X.w461946 b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  refine ⟨fun a => hmem _ (w784135 q ((X.w667821 b).algebraMap_mem a)), ?_⟩
  have := w278675 X b q O hO
  have w291879 : IsLocalRing.maximalIdeal O ≠ ⊥ := by
    intro h
    apply w713276
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have w247376 : (⟨x⁻¹, hinv⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      apply hx
      have : x = (w : K) := by
        have hw' : x⁻¹ * (w : K) = 1 := congrArg Subtype.val hw
        field_simp at hw'
        exact hw'.symm
      rw [this]; exact w.2
    rw [h, Ideal.mem_bot] at w247376
    exact inv_ne_zero hx0 (congrArg Subtype.val w247376)
  have : IsDiscreteValuationRing O :=
    { (inferInstance : IsPrincipalIdealRing O), (inferInstance : IsLocalRing O) with
      not_a_field' := w291879 }
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have w477261 := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have w845218 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have w717177 : O.valuation (ϖ : K) < 1 := by
    rw [← ValuationSubring.valuation_lt_one_iff, w477261]
    exact Ideal.mem_span_singleton_self ϖ
  refine ⟨ϖ, ⟨w845218, fun a => ⟨fun ha => ?_, fun ha => lt_of_le_of_lt ha w717177⟩⟩,
    fun a ha0 => ?_⟩
  · have w278159 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have hm : (⟨a, w278159⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O ⟨a, w278159⟩).2 ha
    rw [w477261, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    have hc' : a = (c : K) * ϖ := (congrArg Subtype.val hc).symm
    rw [hc', map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one c)
  · rcases O.mem_or_inv_mem a with w278159 | w278159
    · have w183632 : (⟨a, w278159⟩ : O) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w183632 hϖ
      refine ⟨n, ?_⟩
      have hu' : a = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul, zpow_natCast]
    · have w183632 : (⟨a⁻¹, w278159⟩ : O) ≠ 0 := fun h =>
        inv_ne_zero ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w183632 hϖ
      refine ⟨-(n : ℤ), ?_⟩
      have hu' : a⁻¹ = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      have w573381 : O.valuation a⁻¹ = O.valuation (ϖ : K) ^ n := by
        rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul]
      rw [map_inv₀] at w573381
      rw [zpow_neg, zpow_natCast, ← w573381, inv_inv]

end w439130.w633140

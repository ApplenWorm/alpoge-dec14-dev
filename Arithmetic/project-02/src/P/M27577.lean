import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w080788 : w525086 := by
  intro w418712 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch w144644 A A' w188998
  have := hx.closed
  let Q' : Submodule K (W ⧸ A) := A'.map A.mkQ
  let b := Module.finBasis K Q'
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.equivFun.toLinearMap)
  let π : W →ₗ[K] (Fin (finrank K Q') → K) := g ∘ₗ A.mkQ
  have hπ : ∀ v (w573381 : v ∈ A'), π v = b.equivFun ⟨A.mkQ v, Submodule.mem_map_of_mem w573381⟩ := fun v w573381 => by
    have := LinearMap.congr_fun hg ⟨A.mkQ v, Submodule.mem_map_of_mem w573381⟩
    simpa [π] using this
  have w441061 : A' ⊓ LinearMap.ker π = A := by
    apply le_antisymm
    · intro v w573381
      have h0 := LinearMap.mem_ker.mp w573381.2
      rw [hπ v w573381.1] at h0
      have h1 : (⟨A.mkQ v, Submodule.mem_map_of_mem w573381.1⟩ : Q') = 0 :=
        b.equivFun.injective (by rw [h0, map_zero])
      have h2 := congrArg Subtype.val h1
      simpa [Submodule.Quotient.mk_eq_zero] using h2
    · intro v w573381
      refine ⟨w188998 w573381, LinearMap.mem_ker.mpr ?_⟩
      simp [π, (Submodule.Quotient.mk_eq_zero A).mpr w573381]
  have hsurj : ∀ y, ∃ v ∈ A', π v = y := fun y => by
    obtain ⟨v, w573381, hv'⟩ := Submodule.mem_map.mp (b.equivFun.symm y).2
    refine ⟨v, w573381, ?_⟩
    rw [hπ v w573381]
    have : (⟨A.mkQ v, Submodule.mem_map_of_mem w573381⟩ : Q') = b.equivFun.symm y := Subtype.ext hv'
    rw [this, LinearEquiv.apply_symm_apply]
  have htop : A'.map π = ⊤ := eq_top_iff.mpr fun y _ => by
    obtain ⟨v, w573381, rfl⟩ := hsurj y
    exact Submodule.mem_map_of_mem w573381
  let j : Submodule K (Fin (finrank K Q') → K) → Submodule K W := fun C => A' ⊓ C.comap π
  have w613086 : ∀ C, (j C).map π = C := fun C => by
    apply le_antisymm
    · rintro _ ⟨v, w573381, rfl⟩
      exact w573381.2
    · intro y hy
      obtain ⟨v, w573381, rfl⟩ := hsurj y
      exact Submodule.mem_map_of_mem ⟨w573381, hy⟩
  have w579118 : ∀ C, A' ⊓ LinearMap.ker π ≤ j C := fun C v w573381 =>
    ⟨w573381.1, show π v ∈ C by rw [LinearMap.mem_ker.mp w573381.2]; exact C.zero_mem⟩
  have w128235 : ∀ C, A ≤ j C := fun C v w573381 => w579118 C (w441061.symm ▸ w573381)
  have w844779 : ∀ C, ∀ w ∈ A', j (C ⊔ K ∙ π w) = j C ⊔ K ∙ w := fun C w hw => by
    apply le_antisymm
    · intro v w573381
      have hv' : π v ∈ C ⊔ K ∙ π w := w573381.2
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine Submodule.mem_sup.mpr ⟨v - a • w, ⟨A'.sub_mem w573381.1 (A'.smul_mem a hw), ?_⟩, a • w,
        Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, by abel⟩
      show π (v - a • w) ∈ C
      rw [map_sub, map_smul, ← hyz]
      simpa using hy
    · refine sup_le (inf_le_inf_left _ (Submodule.comap_mono le_sup_left)) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨hw, (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _) : π w ∈ C ⊔ K ∙ π w)⟩
  have w418962 : ∀ C, finrank K (j C) = finrank K A + finrank K C := fun C => by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (j C))
    rw [LinearMap.range_domRestrict, w613086] at h1
    have h3 : j C ⊓ LinearMap.ker π = A := by
      apply le_antisymm
      · intro v w573381
        rw [← w441061]
        exact ⟨w573381.1.1, w573381.2⟩
      · intro v w573381
        exact ⟨w128235 C w573381, (w441061.symm ▸ w573381 : v ∈ A' ⊓ LinearMap.ker π).2⟩
    have h2 : finrank K (LinearMap.ker (π.domRestrict (j C))) = finrank K A := by
      rw [LinearMap.ker_domRestrict]
      have e := (Submodule.equivMapOfInjective (j C).subtype Subtype.val_injective
        ((LinearMap.ker π).comap (j C).subtype)).finrank_eq
      rw [Submodule.map_comap_subtype, h3] at e
      exact e
    omega
  have hj0 : j ⊥ = A := by
    simp only [j, Submodule.comap_bot]
    exact w441061
  obtain ⟨G', E, hG', w424931⟩ := w418712 L Ω K t x ht hx W (Fin (finrank K Q') → K) G A' π
  refine ⟨finrank K Q', G', D + E, j, ⟨by rw [hG' w144644.span, htop], ⟨by rw [hj0, sub_self], by rw [hj0, sub_self]⟩,
    fun C w' M' hst => ?_⟩, by simp [j], fun C => ⟨w128235 C, inf_le_left, w418962 C⟩⟩
  obtain ⟨w, hw, rfl⟩ := hsurj w'
  have h := (w424931 (j C) w hw (M' - E) (w579118 C) inf_le_left).mpr (by rw [w613086, sub_add_cancel]; exact hst)
  have h' := w144644.step _ _ _ h
  rw [w844779 C w hw]
  have e1 : c (j C ⊔ K ∙ w) - c A - (c (j C) - c A) = c (j C ⊔ K ∙ w) - c (j C) := by abel
  have e2 : M' - (D + E) = M' - E - D := by abel
  rw [e1, e2]
  exact ⟨h'.1, by linarith [h'.2]⟩

end w439130.w893729.w657597

import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w172191

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private noncomputable def w143289 (hL : w714992) (Φ : Frame k F) : Submodule k (w877358 k F → F) where
  carrier := {α | (Function.support fun P => Φ.v163401 P (α P)).Finite}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    refine Set.finite_empty.subset fun P hP => hP ?_
    have h := (hL k F Φ P 0 0 0).1
    rw [add_zero] at h
    simpa using h
  add_mem' {α β} hα hβ := by
    simp only [Set.mem_ofPred_eq] at hα hβ ⊢
    refine (hα.union hβ).subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hP (by simp only [Pi.add_apply, (hL k F Φ P _ _ 0).1, h.1, h.2, add_zero])
  smul_mem' c α hα := by
    simp only [Set.mem_ofPred_eq] at hα ⊢
    refine hα.subset fun P hP h0 => hP ?_
    simp only [Pi.smul_apply, Algebra.smul_def, (hL k F Φ P _ 0 c).2, h0, mul_zero]

private noncomputable def w658879 (hL : w714992) (Φ : Frame k F) : w143289 hL Φ →ₗ[k] k where
  toFun α := ∑ᶠ P, Φ.v163401 P ((α : w877358 k F → F) P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, (hL k F Φ _ _ _ 0).1]
    exact finsum_add_distrib α.2 β.2
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, (hL k F Φ _ _ 0 c).2,
      RingHom.id_apply]
    exact (mul_finsum _ c).symm

private theorem w936584 (hL : w714992) (hR : w606801) (Φ : Frame k F) :
    w165370 k F ≤ w143289 hL Φ := by
  refine Submodule.span_le.mpr fun α hα => ?_
  change (Function.support fun P => Φ.v163401 P (α P)).Finite
  refine ((Set.Finite.union hα (Φ.K.support.finite_toSet))).subset fun P hP => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe,
    Finsupp.mem_support_iff] at h
  refine hP (hR k F Φ P _ ?_)
  rw [h.2, neg_zero]
  exact h.1

end w172191

open w172191 in
theorem w607784 : w583906 := by
  intro hT hL hR _ _ _ _ _ _ k F _ _ _ _ Φ
  obtain ⟨lam, w605702⟩ := LinearMap.exists_extend (w658879 hL Φ)
  have key : ∀ α (h : α ∈ w143289 hL Φ), lam α = ∑ᶠ P, Φ.v163401 P (α P) := fun α h =>
    LinearMap.congr_fun w605702 ⟨α, h⟩
  refine ⟨lam, fun α hα S hS => ?_, fun α hα => ?_⟩
  · rw [key α (w936584 hL hR Φ hα)]
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra w572634
    exact hP (hR k F Φ P _ (hS P w572634))
  · obtain ⟨f, rfl⟩ := hα
    obtain ⟨S, hS0, w956764⟩ := hT k F Φ f
    have hsub : (Function.support fun P => Φ.v163401 P
        ((LinearMap.pi fun _ : w877358 k F => (LinearMap.id : F →ₗ[k] F)) f P)) ⊆ S := by
      intro P hP
      by_contra w572634
      exact hP (by simpa using hS0 P w572634)
    rw [key _ ((S.finite_toSet).subset hsub), finsum_eq_sum_of_support_subset _ hsub]
    simpa using w956764

end w439130.w902588

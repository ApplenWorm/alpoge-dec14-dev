import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w823593.w709884

variable {k d : ℕ}

theorem w107435 (hP : w734492) (hk : 0 < k) (u : w209440 k d) {T₀ : ℂ}
    (h : (u.F T₀).Separable) :
    ∃ W : Set ℂ, IsOpen W ∧ T₀ ∈ W ∧ ∃ Y : ℂ → ℂ → ℂ,
      (∀ y ∈ (u.F T₀).roots.toFinset, DifferentiableOn ℂ (Y y) W) ∧
      ∀ T ∈ W, (u.F T).Separable ∧ (u.F T).roots = (u.F T₀).roots.toFinset.val.map fun y => Y y T := by
  classical
  obtain ⟨hcov, hopen, w220781⟩ := hP k d hk
  obtain ⟨w295639, -, -, -, w938110⟩ := w220781 u
  obtain ⟨-, U, hxU, hU, -, H, hH⟩ := hcov (u, T₀) h
  have hsymm : ∀ (x : U) i, (H.symm (x, i)).1.1.1 = x.1 := by
    intro x i
    have := hH (H.symm (x, i))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  let W : Set ℂ := {T | ((u, T) : w209440 k d × ℂ) ∈ U} ∩ {T | (u.F T).Separable}
  have w909655 : IsOpen W := by
    refine IsOpen.inter (hU.preimage (by fun_prop)) ?_
    exact hopen.preimage (f := fun T : ℂ => ((u, T) : w209440 k d × ℂ)) (by fun_prop)
  let Y : ℂ → ℂ → ℂ := fun y T => if hT : ((u, T) : w209440 k d × ℂ) ∈ U ∧ (u.F T₀).IsRoot y then
    (H.symm (⟨(u, T), hT.1⟩, (H ⟨⟨((u, T₀), y), hT.2⟩, hxU⟩).2)).1.1.2 else 0
  have w432456 : ∀ (x : U) i, (x.1.1.F x.1.2).IsRoot (H.symm (x, i)).1.1.2 := by
    intro x i
    have h1 := (H.symm (x, i)).1.2
    rw [hsymm] at h1
    exact h1
  have hY : ∀ y (hy : (u.F T₀).IsRoot y) T (hT : T ∈ W), Y y T =
      (H.symm (⟨(u, T), hT.1⟩, (H ⟨⟨((u, T₀), y), hy⟩, hxU⟩).2)).1.1.2 := by
    intro y hy T hT
    simp only [Y]
    split_ifs with h'
    · rfl
    · exact absurd ⟨hT.1, hy⟩ h'
  have hcont : ∀ y, (u.F T₀).IsRoot y → ContinuousOn (Y y) W := by
    intro y hy
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (Y y) = fun T : W =>
        (H.symm (⟨(u, T.1), T.2.1⟩, (H ⟨⟨((u, T₀), y), hy⟩, hxU⟩).2)).1.1.2 := by
      funext T
      exact hY y hy T.1 T.2
    rw [this]
    fun_prop
  have hmem : ∀ y, (u.F T₀).IsRoot y → ∀ T ∈ W, (u.F T).IsRoot (Y y T) := by
    intro y hy T hT
    rw [hY y hy T hT]
    exact w432456 ⟨(u, T), hT.1⟩ _
  refine ⟨W, w909655, ⟨hxU, h⟩, Y, fun y hy => ?_, fun T hT => ⟨hT.2, ?_⟩⟩
  · have hy' : (u.F T₀).IsRoot y := (Polynomial.mem_roots h.ne_zero).1 (Multiset.mem_toFinset.1 hy)
    exact w938110 W (Y y) w909655 (hcont y hy') fun T hT => ⟨hT, hT.2, hmem y hy' T hT⟩
  · have hz : ∀ y (hy : (u.F T₀).IsRoot y),
        H ⟨⟨((u, T₀), y), hy⟩, hxU⟩ = (⟨(u, T₀), hxU⟩, (H ⟨⟨((u, T₀), y), hy⟩, hxU⟩).2) :=
      fun y hy => Prod.ext (Subtype.ext (hH _)) rfl
    have hinj : Set.InjOn (fun y => Y y T) ((u.F T₀).roots.toFinset : Set ℂ) := by
      intro y hy y' hy' w315725
      have hy₁ : (u.F T₀).IsRoot y := (Polynomial.mem_roots h.ne_zero).1 (Multiset.mem_toFinset.1 hy)
      have hy₂ : (u.F T₀).IsRoot y' := (Polynomial.mem_roots h.ne_zero).1 (Multiset.mem_toFinset.1 hy')
      simp only [hY y hy₁ T hT, hY y' hy₂ T hT] at w315725
      have hw := H.symm.injective (Subtype.ext (Subtype.ext (Prod.ext
        ((hsymm _ _).trans (hsymm _ _).symm) w315725)))
      have hi := congrArg Prod.snd hw
      have w808970 := H.injective ((hz y hy₁).trans ((congrArg _ hi).trans (hz y' hy₂).symm))
      exact congrArg (fun w => w.1.1.2) w808970
    have hnd : ((u.F T₀).roots.toFinset.val.map fun y => Y y T).Nodup :=
      Multiset.Nodup.map_on (fun y hy y' hy' => hinj hy hy') (u.F T₀).roots.toFinset.nodup
    symm
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).2 fun a ha => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
      have hy₁ : (u.F T₀).IsRoot y := (Polynomial.mem_roots h.ne_zero).1 (Multiset.mem_toFinset.1 hy)
      exact (Polynomial.mem_roots hT.2.ne_zero).2 (hmem y hy₁ T hT)
    · rw [Multiset.card_map, Finset.card_val, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots h),
        IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree, (w295639 T).2, (w295639 T₀).2]

end w439130.w705092.w823593.w709884

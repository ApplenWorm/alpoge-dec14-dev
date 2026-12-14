module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w250134

open Module

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem w448871 {V ι : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Finite ι] (w : ι → V) (hw : Submodule.span F (Set.range w) = ⊤)
    (n : ℕ) (hn : finrank F V = n) :
    ∃ J : Fin n → ι, LinearIndependent F (w ∘ J) ∧
      ∀ i, ∃ c : Fin n → F, (∀ a, v (c a) ≤ 1) ∧ w i = ∑ a, c a • w (J a) := by
  subst hn
  classical
  obtain ⟨κ, a, ha, w172302, w339996⟩ := exists_linearIndependent' F w
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let w310691 : Basis κ F V := Basis.mk w339996 (by rw [w172302, hw])
  let eqv : Fin (finrank F V) ≃ κ := (Fintype.equivFinOfCardEq (finrank_eq_card_basis w310691).symm).symm
  have w595055 : LinearIndependent F (w ∘ (a ∘ eqv)) := w339996.comp eqv eqv.injective
  let w277002 : Basis (Fin (finrank F V)) F V :=
    Basis.mk w595055 (w595055.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have w055743 : ⇑w277002 = w ∘ (a ∘ eqv) := Basis.coe_mk _ _
  have : Nonempty (Fin (finrank F V) → ι) := ⟨a ∘ eqv⟩
  obtain ⟨J, w513829⟩ := Finite.exists_max fun K : Fin (finrank F V) → ι => v (w277002.det (w ∘ K))
  have h1 : w277002.det (w ∘ (a ∘ eqv)) = 1 := by rw [← w055743]; exact w277002.det_self
  have w713276 : w277002.det (w ∘ J) ≠ 0 := by
    intro h
    have := w513829 (a ∘ eqv)
    simp [h1, h] at this
  obtain ⟨w214412, w815419⟩ := (Module.Basis.is_basis_iff_det w277002).2 (isUnit_iff_ne_zero.2 w713276)
  refine ⟨J, w214412, fun i => ⟨fun k => (Basis.mk w214412 w815419.ge).coord k (w i), fun k => ?_, ?_⟩⟩
  · have hk := LinearMap.congr_fun (w277002.det_smul_mk_coord_eq_det_update w214412 w815419.ge k) (w i)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply] at hk
    have hc : (Basis.mk w214412 w815419.ge).coord k (w i) =
        w277002.det (w ∘ Function.update J k i) * (w277002.det (w ∘ J))⁻¹ := by
      rw [Function.comp_update, eq_mul_inv_iff_mul_eq₀ w713276, mul_comm]
      exact hk
    have w573381 : v (w277002.det (w ∘ J)) ≠ 0 := (Valuation.ne_zero_iff v).2 w713276
    dsimp only
    rw [hc, map_mul, map_inv₀]
    calc v (w277002.det (w ∘ Function.update J k i)) * (v (w277002.det (w ∘ J)))⁻¹
        ≤ v (w277002.det (w ∘ J)) * (v (w277002.det (w ∘ J)))⁻¹ := by
          gcongr
          exact w513829 _
      _ = 1 := mul_inv_cancel₀ w573381
  · conv_lhs => rw [← (Basis.mk w214412 w815419.ge).sum_repr (w i)]
    simp [Basis.coord_apply]

theorem w735532 {E ι : Type} [AddCommGroup E] [Module F E] [Finite ι] (m : ι → E) :
    ∃ J : Fin (finrank F (Submodule.span F (Set.range m))) → ι, LinearIndependent F (m ∘ J) ∧
      ∀ i, ∃ c : Fin (finrank F (Submodule.span F (Set.range m))) → F,
        (∀ a, v (c a) ≤ 1) ∧ m i = ∑ a, c a • m (J a) := by
  set U := Submodule.span F (Set.range m)
  have : FiniteDimensional F U := FiniteDimensional.span_of_finite F (Set.finite_range m)
  let m' : ι → U := fun i => ⟨m i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hm' : Submodule.span F (Set.range m') = ⊤ := by
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  obtain ⟨J, hli, hc⟩ := w448871 v m' hm' _ rfl
  refine ⟨J, hli.map' U.subtype (Submodule.ker_subtype U), fun i => ?_⟩
  obtain ⟨c, hc1, w009678⟩ := hc i
  refine ⟨c, hc1, ?_⟩
  have := congrArg Subtype.val w009678
  simpa [m'] using this

theorem w693585 {E ι : Type} [AddCommGroup E] [Module F E] [Fintype ι] (m : ι → E) :
    ∃ J : Fin (finrank F (Submodule.span F (Set.range m))) → ι, LinearIndependent F (m ∘ J) ∧
      ∀ b : ι → F, (∀ i, v (b i) ≤ 1) → ∃ c : Fin (finrank F (Submodule.span F (Set.range m))) → F,
        (∀ a, v (c a) ≤ 1) ∧ ∑ i, b i • m i = ∑ a, c a • m (J a) := by
  obtain ⟨J, hli, hc⟩ := w735532 v m
  choose c hc1 w009678 using hc
  refine ⟨J, hli, fun b hb => ⟨fun a => ∑ i, b i * c i a, fun a => ?_, ?_⟩⟩
  · refine v.map_sum_le fun i _ => ?_
    rw [map_mul]
    exact mul_le_one' (hb i) (hc1 i a)
  · conv_lhs => enter [2, i]; rw [w009678 i]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm

open Classical in
theorem w834728 {ι : Type} [Finite ι] (E : Submodule F (ι → F)) :
    ∃ (e : Basis (Fin (finrank F E)) F E) (J : Fin (finrank F E) → ι),
      (∀ a b, (e a : ι → F) (J b) = if a = b then 1 else 0) ∧ ∀ a i, v ((e a : ι → F) i) ≤ 1 := by
  let m : ι → Module.Dual F E := fun i => (LinearMap.proj i : (ι → F) →ₗ[F] F).comp E.subtype
  have hm : Submodule.span F (Set.range m) = ⊤ := by
    have w734129 : (Submodule.span F (Set.range m)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_dualCoannihilator] at hx
      rw [Submodule.mem_bot]
      ext i
      simpa [m] using hx (m i) (Submodule.subset_span (Set.mem_range_self i))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span F (Set.range m)), w734129,
      Submodule.dualAnnihilator_bot]
  obtain ⟨J, hli, hc⟩ :=
    w448871 v m hm _ (Subspace.dual_finrank_eq (K := F) (V := E))
  let f : Basis (Fin (finrank F E)) F (Module.Dual F E) :=
    Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp [Subspace.dual_finrank_eq])).ge
  let e : Basis (Fin (finrank F E)) F E := f.dualBasis.map (Module.evalEquiv F E).symm
  have key : ∀ a (φ : Module.Dual F E), φ (e a) = f.dualBasis a φ := by
    intro a φ
    have := LinearEquiv.apply_symm_apply (Module.evalEquiv F E) (f.dualBasis a)
    rw [← this]
    simp [e]
  have w513829 : ∀ a b, (e a : ι → F) (J b) = if b = a then 1 else 0 := by
    intro a b
    change m (J b) (e a) = _
    rw [key, ← f.dualBasis_apply_self]
    simp [f]
  refine ⟨e, J, fun a b => ?_, fun a i => ?_⟩
  · rw [w513829]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · obtain ⟨c, hc1, w009678⟩ := hc i
    have : (e a : ι → F) i = c a := by
      change m i (e a) = _
      rw [w009678]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [show ∀ b, m (J b) (e a) = if b = a then 1 else 0 from fun b => w513829 a b]
      simp
    rw [this]
    exact hc1 a

end w439130.w250134

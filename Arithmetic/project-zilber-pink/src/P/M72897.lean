import Mathlib
import P.M16618
set_option autoImplicit false

namespace w230523

open Filter Topology Module

private def w441619 (ι : Type) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun := w011396
  map_add' a b := by ext i; simp [w011396]
  map_smul' c a := by ext i; simp [w011396]

private theorem w775704 (ι : Type) : Function.Injective (w441619 ι) := by
  intro a b h
  funext i
  have := congrFun h i
  simpa [w441619, w011396] using this

private theorem w451823 {ι : Type} [Fintype ι] (a : ι → ℤ) (ha : a ≠ 0) : 1 ≤ ‖w011396 a‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have h1 : (1 : ℝ) ≤ |(a i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi
  calc (1 : ℝ) ≤ ‖w011396 a i‖ := by simpa [w011396, Real.norm_eq_abs] using h1
    _ ≤ ‖w011396 a‖ := norm_le_pi_norm (w011396 a) i

private theorem w757911 (ι : Type) [Fintype ι] [DecidableEq ι] :
    Submodule.span ℝ (Set.range (w011396 : (ι → ℤ) → ι → ℝ)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ ι).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i 1, ?_⟩
  funext j
  by_cases h : j = i
  · subst h; simp [w011396]
  · simp [w011396, h]

private theorem w432977 {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [ProperSpace C] (Γ : AddSubgroup C) (h : ∀ r : ℝ, 0 < r → ∃ x ∈ Γ, x ≠ 0 ∧ ‖x‖ < r) :
    ∃ w : C, ‖w‖ = 1 ∧ ∀ t : ℝ, ∃ x : ℕ → C, (∀ k, x k ∈ Γ) ∧ Tendsto x atTop (𝓝 (t • w)) := by
  choose γ w468408 w528902 w632602 using fun k : ℕ => h (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hnorm : Tendsto (fun k => ‖γ k‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) (fun k => (w632602 k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ k, 0 < ‖γ k‖ := fun k => norm_pos_iff.mpr (w528902 k)
  have hu : ∀ k, ‖γ k‖⁻¹ • γ k ∈ Metric.sphere (0 : C) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne']
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : C) 1).tendsto_subseq hu
  refine ⟨w, by simpa using hw, fun t => ?_⟩
  refine ⟨fun k => ⌊t / ‖γ (φ k)‖⌋ • γ (φ k), fun k => Γ.zsmul_mem (w468408 _) _, ?_⟩
  have hr : Tendsto (fun k => ‖γ (φ k)‖) atTop (𝓝 0) := hnorm.comp hφ.tendsto_atTop
  have hfl : Tendsto (fun k => (⌊t / ‖γ (φ k)‖⌋ : ℝ) * ‖γ (φ k)‖) atTop (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hr
    have hp := hpos (φ k)
    have h1 := (le_div_iff₀ hp).mp (Int.floor_le (t / ‖γ (φ k)‖))
    have h2 := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / ‖γ (φ k)‖))
    rw [add_mul, one_mul] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine (hfl.smul hlim).congr (fun k => ?_)
  rw [Function.comp_apply]
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos (φ k)).ne', mul_one, Int.cast_smul_eq_zsmul]

theorem w701404 : w029086 := by
  intro ι _ _ U L N hN hL
  classical
  obtain ⟨C, w899486⟩ := Submodule.exists_isCompl U
  set π : (ι → ℝ) →ₗ[ℝ] C := Submodule.projectionOnto C U w899486.symm with hπ
  set g : (ι → ℤ) →ₗ[ℤ] C := (π.restrictScalars ℤ).comp (w441619 ι) with w799495
  have hg : ∀ a, g a = π (w011396 a) := fun a => rfl
  have w441061 : ∀ a, g a = 0 ↔ w011396 a ∈ U := fun a => by
    rw [hg, hπ, Submodule.projectionOnto_apply_eq_zero_iff]
  have key : ∀ a, ((g a : C) : ι → ℝ) = -(Submodule.projectionOnto U C w899486 (w011396 a) : ι → ℝ) + w011396 a := by
    intro a
    rw [hg, eq_neg_add_iff_add_eq]
    have h := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id w899486) (w011396 a)
    simpa [hπ] using h
  by_cases hd : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ LinearMap.range g, x ≠ 0 → r ≤ ‖x‖
  · left
    obtain ⟨r, hr, w122743⟩ := hd
    have w477261 : Submodule.span ℝ ((LinearMap.range g : Submodule ℤ C) : Set C) = ⊤ := by
      have w181343 : ((LinearMap.range g : Submodule ℤ C) : Set C) = π '' Set.range w011396 := by
        ext x
        simp only [LinearMap.coe_range, Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨a, rfl⟩; exact ⟨w011396 a, ⟨a, rfl⟩, (hg a).symm⟩
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, hg a⟩
      rw [w181343, ← Submodule.map_span, w757911, Submodule.map_top, hπ,
        Submodule.range_projectionOnto]
    have : DiscreteTopology (LinearMap.range g) :=
      DiscreteTopology.of_forall_le_norm hr fun x hx =>
        w122743 x x.2 (by simpa using hx)
    have : IsZLattice ℝ (LinearMap.range g) := ⟨w477261⟩
    have hrank : finrank ℤ (LinearMap.range g) = finrank ℝ C := ZLattice.rank ℝ _
    have w532567 : finrank ℤ (LinearMap.range g) + finrank ℤ (LinearMap.ker g) = Fintype.card ι := by
      rw [← g.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank,
        Module.finrank_fintype_fun_eq_card]
    have hdim : finrank ℝ U + finrank ℝ C = Fintype.card ι := by
      rw [Submodule.finrank_add_eq_of_isCompl w899486, Module.finrank_fintype_fun_eq_card]
    have w370123 : finrank ℤ (LinearMap.ker g) = finrank ℝ U := by omega
    set s : Set (ι → ℝ) := {x | x ∈ U ∧ ∃ a, x = w011396 a} with hs
    have w060662 : s = w441619 ι '' (LinearMap.ker g : Set (ι → ℤ)) := by
      ext x
      simp only [hs, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, w441061]
      constructor
      · rintro ⟨hx, a, rfl⟩; exact ⟨a, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨ha, a, rfl⟩
    have w744592 : Submodule.span ℤ s = (LinearMap.ker g).map (w441619 ι) := by
      rw [w060662, ← Submodule.map_span, Submodule.span_eq]
    have hdisc : DiscreteTopology (Submodule.span ℤ s) := by
      refine DiscreteTopology.of_forall_le_norm one_pos fun x hx => ?_
      have hx' : (x : ι → ℝ) ∈ (LinearMap.ker g).map (w441619 ι) := w744592 ▸ x.2
      obtain ⟨a, -, ha⟩ := hx'
      have ha0 : a ≠ 0 := by
        rintro rfl
        apply hx
        ext1
        simpa using ha.symm
      calc (1 : ℝ) ≤ ‖w011396 a‖ := w451823 a ha0
        _ = ‖x‖ := by rw [show w011396 a = (x : ι → ℝ) from ha]; rfl
    have w688553 := Real.finrank_eq_int_finrank_of_discrete hdisc
    have hint : Set.finrank ℤ s = finrank ℝ U := by
      rw [Set.finrank, w744592, ← w370123]
      exact ((LinearMap.ker g).equivMapOfInjective _ (w775704 ι)).finrank_eq.symm
    have hle : Submodule.span ℝ s ≤ U := Submodule.span_le.mpr fun x hx => hx.1
    have heq : Submodule.span ℝ s = U :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [← Set.finrank, w688553, hint])
    exact heq.ge
  · right
    push Not at hd
    have : ProperSpace C := FiniteDimensional.proper_real C
    obtain ⟨w, hw1, hw⟩ := w432977 (LinearMap.range g).toAddSubgroup hd
    refine ⟨(w : ι → ℝ), ?_, fun t => ?_⟩
    · intro w616946
      have hmem : (w : ι → ℝ) ∈ U ⊓ C := ⟨w616946, w.2⟩
      rw [w899486.inf_eq_bot, Submodule.mem_bot] at hmem
      have : w = 0 := Subtype.ext hmem
      simp [this] at hw1
    · obtain ⟨x, w779183, hx⟩ := hw (t / N)
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hlim : Tendsto (fun k => ((N • x k : C) : ι → ℝ)) atTop (𝓝 (t • (w : ι → ℝ))) := by
        have h1 := (continuous_subtype_val.tendsto _).comp (hx.const_smul (N : ℝ))
        convert h1 using 1
        · funext k
          simp [Nat.cast_smul_eq_nsmul]
        · simp [smul_smul, mul_div_cancel₀ t hN']
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      obtain ⟨a, ha⟩ := w779183 k
      refine ⟨_, neg_mem (Submodule.projectionOnto U C w899486 (w011396 (N • a))).2, N • a, hL a, ?_⟩
      rw [← key, ← ha, map_nsmul]

end w230523

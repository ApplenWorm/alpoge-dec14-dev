import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208

private theorem w533330 {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have w112245 : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) w112245
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def v938832 (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem w108018 {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (v938832 F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem w242653 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem w598538 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    v938832 F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [w108018, w541206.w752861, w242653]
  by_cases h : n = 0 <;> simp [h]

private theorem w274456 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [w242653, w541206.w752861]

theorem w849628 : w253648 := by
  intro hS F E _ _ _ g A C Φ D Ψ μ v hC hΦ hA hD hΨ hμ hbound
  set w437681 : Eˣ := Units.mk0 μ hμ with w069185
  have w624881 : ∀ n : ℤ, ((w437681 ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, w069185, Units.val_mk0]
  obtain ⟨σ, hσ, w617200⟩ := ((hS.w700253 E).2 w437681).1
  let ρ : A →+* E⸨X⸩ := (v938832 F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (v938832 F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, w598538, w274456,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  refine ⟨ι, hμ, ?_, ?_⟩
  · intro f
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      subst this
      simp
    set n := f.1.order
    have hlc : f.1.coeff n ≠ 0 := by
      have := HahnSeries.leadingCoeff_eq_zero.not.2 hf
      rwa [HahnSeries.leadingCoeff_eq] at this
    have h0 : ∀ m < n, f.1.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    obtain ⟨h1, w709795⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (v938832 F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [w108018, h1 m hm, map_zero]
    obtain ⟨h3, w492195⟩ := hΨ.1 n _ h2
    obtain ⟨h4, w300638⟩ := hσ n _ h3
    have w107972 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (v938832 F E (Φ f.1)))).coeff n = _
      rw [w300638, w492195, w108018, w709795, w624881]
      simp
    have w713276 : (ι f).coeff n ≠ 0 := by
      rw [w107972]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := w533330 (fun m hm => by rw [hι]; exact h4 m hm) w713276
    refine ⟨ho, ?_⟩
    rw [hl, w107972, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have w295639 : w371391 k (D.f k) := (hS.w814691 E g D hD).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have w303194 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hA] at w303194
      obtain ⟨a, ha, w110581⟩ := Subalgebra.mem_map.1 w303194
      refine ⟨⟨a, ha⟩, ?_⟩
      show v938832 F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← w110581]
      rfl
    have w890727 := ((hS.w814691 F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
    have w176903 := ((hS.w814691 E g _ w890727).1 y).1 hy
    have w751302 : y ∈ Submodule.span E (Set.range ρ) := by
      rw [w176903]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    have w374439 : σ (D.f k) ∈ Submodule.span E (Set.range ι) := by
      rw [← hyk]
      change σ (Ψ y) ∈ _
      clear hyk w176903 hy
      induction w751302 using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        exact Submodule.subset_span ⟨a, (hι a).symm⟩
      | zero => simp
      | add z z' _ _ hz hz' =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hz hz'
      | smul c z _ hz =>
        rw [w541206.w825002, w541206.w825002]
        exact Submodule.smul_mem _ _ hz
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, w617200, w624881, smul_eq_mul]
    refine ⟨μ ^ k • σ (D.f k), Submodule.smul_mem _ _ w374439, ?_⟩
    have w800715 : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, w295639.2 m hm, mul_zero, mul_zero]
    have w313712 : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, w295639.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := w533330 w800715 (by rw [w313712]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, w313712], fun n => ?_⟩
    by_cases hn : n < -(k : ℤ)
    · rw [w800715 n hn, map_zero]
      exact zero_le_one
    · obtain ⟨w, hw⟩ : ∃ w : ℕ, n = (w : ℤ) - k := ⟨(n + k).toNat, by omega⟩
      have heq : (μ ^ k • σ (D.f k)).coeff n = μ ^ w * D.c k w := by
        rw [hcoeff, ← mul_assoc, w569116.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
        congr 2
        omega
      rw [heq]
      exact hbound k hk w

end w439130.w705092.w541206.v476208

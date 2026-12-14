module
public import P.M30898
public import P.M04074
public import P.M60120
public import P.M44279

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267
open MvPolynomial w439130.w329409.w875754 w631147

theorem w374905 : w631147 := by
  intro pole place comap K M ι _ _ _ _ _ _ n τ R D H ρ hτ w150026 hKM w126389 w718016 w054985 w921091 w152520 w795290 w139878 hρ
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := w150026
  obtain ⟨g, hg⟩ := w718016
  set u : Finset M := t.image (algebraMap K M) ∪ g ∪ Finset.univ.biUnion (fun j => g.image (D j)) ∪ {ρ}
  set K₁ := IntermediateField.adjoin ℚ (u : Set M)
  have hu : ∀ y ∈ u, y ∈ K₁ := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have hsK : ∀ j, ∀ x ∈ (g : Set M), x ∈ K₁ ∧ D j x ∈ K₁ := by
    intro j x hx
    refine ⟨hu x (by simp [u, Finset.mem_coe.mp hx]), hu _ ?_⟩
    simp only [u, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    exact Or.inl (Or.inr ⟨j, Finset.mem_univ _, x, hx, rfl⟩)
  have w939040 : ∀ x ∈ (g : Set M), x ∈ R := fun x hx => hg ▸ Algebra.subset_adjoin hx
  have w447781 : R ≤ K₁.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le fun x hx => hu x (by simp [u, Finset.mem_coe.mp hx])
  have w556433 : ρ ∈ K₁ := hu ρ (by simp [u])
  have w846991 : ∀ x : K, algebraMap K M x ∈ K₁ := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (t : Set K) := ht ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hu _ (by simp [u, Finset.mem_coe.mp hx])
    | algebraMap q => rw [← IsScalarTower.algebraMap_apply]; exact K₁.algebraMap_mem q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  set F := IntermediateField.adjoin ℚ (g : Set M)
  have w845738 : R ≤ F.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  have hstab : ∀ j, ∀ y ∈ K₁, D j y ∈ K₁ := fun j y hy =>
    w060362 (D j) F K₁ (w711366 (D j) K₁ g (hsK j)) hy
      (IsAlgebraic.tower_top_of_subalgebra_le w845738 (w126389 y)).isIntegral
  set R₁ : Subalgebra ℚ K₁ := R.comap K₁.val with hR₁
  let d := fun j => w132405 (D j) K₁ (hstab j)
  let φ₀ : R₁ →+* R :=
    { toFun := fun r => ⟨((r : K₁) : M), r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ₀ :=
    ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : M)) hab)),
      fun r => ⟨⟨⟨r, w447781 r.2⟩, r.2⟩, rfl⟩⟩
  let φ := RingEquiv.ofBijective φ₀ hφ
  have hcomp : (algebraMap R M).comp (φ : R₁ →+* R) = (K₁.val : K₁ →+* M).comp (algebraMap R₁ K₁) :=
    RingHom.ext fun _ => rfl
  have hinj : Function.Injective (K₁.val : K₁ →+* M) := Subtype.val_injective
  have hint : ∀ y : K₁, IsIntegral R (y : M) → IsIntegral R₁ y := fun y hy =>
    w934317 φ (K₁.val : K₁ →+* M) hinj hcomp hy
  have w735191 : (⊤ : IntermediateField ℚ K₁).FG := by
    refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' (u : Set M),
      u.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
    apply IntermediateField.map_injective K₁.val
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, hu y hy⟩, rfl⟩), ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have w326963 : R₁.FG := by
    refine Subalgebra.fg_of_fg_map R₁ K₁.val Subtype.val_injective ?_
    rw [hR₁, Subalgebra.map_comap_eq, inf_eq_left.mpr fun r hr => ⟨⟨r, w447781 hr⟩, rfl⟩]
    exact ⟨g, hg⟩
  have w740166 : ∀ y : K₁, IsAlgebraic R₁ y := fun y =>
    (isAlgebraic_ringHom_iff_of_comp_eq φ (K₁.val : K₁ →+* M) hinj hcomp).mp (w126389 y)
  have w131929 : H ∈ K₁ := w447781 w921091
  have w784983 : ¬ IsIntegral R₁ (⟨ρ, w556433⟩ : K₁) := fun h =>
    hρ (by simpa using IsIntegral.map_of_comp_eq (φ : R₁ →+* R) (K₁.val : K₁ →+* M) hcomp h)
  obtain ⟨s, T, v, hT, w910205, w447984, w463900, z, hz, w138866⟩ := w718779 pole place R₁ d ⟨H, w131929⟩ ⟨ρ, w556433⟩ w735191
    w740166 w326963 (fun j r hr => hint _ (by simpa [d] using w054985 j _ hr)) w921091 (fun e => w152520 (congrArg Subtype.val e))
    (fun j => hint _ (by simpa [d] using w795290 j)) (hint _ (by simpa using w139878)) w784983
  have : Algebra.IsAlgebraic K M := hKM
  have : Algebra.IsAlgebraic K₁ M := ⟨fun y => IsAlgebraic.tower_top_of_subalgebra_le w447781 (w126389 y)⟩
  obtain rfl := w339840 (M := M) hτ hT
  obtain ⟨O, hO⟩ := w753487 (K₁.val : K₁ →+* M) v.valuationSubring
  have hmem : ∀ y : K₁, (y : M) ∈ O ↔ v y ≤ 1 := fun y => by
    rw [← Valuation.mem_valuationSubring_iff, ← hO, ValuationSubring.mem_comap]
    rfl
  have w873977 : ρ ∉ O := fun h => absurd ((hmem ⟨ρ, w556433⟩).mp h) (not_le.mpr w447984)
  have w157548 : V.w052580.w556954 ℚ (s + 1) O := by
    refine ⟨fun a => (hmem (algebraMap ℚ K₁ a)).mpr (w910205 _ (R₁.algebraMap_mem a)),
      fun h => w873977 (h ▸ ValuationSubring.mem_top _), fun i => (z i : M), fun i => (hmem (z i)).mpr (hz i),
      fun P hP => ?_⟩
    have hP1 := w138866 P hP
    have hy0 : aeval z P ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
    have w107972 : aeval (fun i => (z i : M)) P = ((aeval z P : K₁) : M) := (comp_aeval_apply (f := z) K₁.val P).symm
    erw [w107972]
    refine w949754 O.valuation (fun h => hy0 (Subtype.val_injective h))
      ((O.valuation_le_one_iff _).mpr ((hmem _).mpr hP1.le)) ((O.valuation_le_one_iff _).mpr ?_)
    rw [← IntermediateField.coe_inv, hmem, map_inv₀, hP1, inv_one]
  refine ⟨O, comap K M (s + 1) O hKM w157548, fun r hr => (hmem ⟨r, w447781 hr⟩).mpr (w910205 _ hr), w873977, fun j x => ?_⟩
  exact (hmem (d j ⟨_, w846991 x⟩ / ⟨_, w846991 x⟩)).mpr (w463900 j _)

end w439130.v875870.w604267

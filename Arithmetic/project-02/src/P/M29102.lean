import P.M82706

noncomputable section
namespace w439130.w893729.w052580
open Module NumberField w285463
open scoped TensorProduct

theorem w424054.flat {R O V : Type} [CommRing R] [AddCommGroup O] [Module R O] [Module.Flat R O] [AddCommGroup V]
    [Module R V] {n : ℕ} (N : Fin n → Submodule R V) (x : O ⊗[R] V)
    (h : ∀ i, x ∈ LinearMap.range ((N i).subtype.lTensor O)) : x ∈ LinearMap.range ((⨅ i, N i).subtype.lTensor O) := by
  have e : ⨅ i, N i = LinearMap.ker (LinearMap.pi fun i => (N i).mkQ) := by simp [LinearMap.ker_pi]
  rw [e]
  refine (Module.Flat.lTensor_exact O (LinearMap.exact_subtype_ker_map (LinearMap.pi fun i => (N i).mkQ)) x).1
    ((TensorProduct.piRight R R O _).injective (funext fun i => ?_))
  have h1 : ∀ y, TensorProduct.piRight R R O _ ((LinearMap.pi fun i => (N i).mkQ).lTensor O y) i =
      (N i).mkQ.lTensor O y := fun y => by
    induction y with
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  rw [h1, map_zero]
  exact (Module.Flat.lTensor_exact O (LinearMap.exact_subtype_mkQ (N i)) x).2 (h i)

theorem w424054 : w955533 := by
  intro k _ E K _ _ _ _ hK d t m _ _ _ _ L K' _ _ _ _ _ _ _ _ _ d' hadj _ _ n N O φ h
  have := (k.w012388 E K L K' hK inferInstance hadj).1.symm
  let _ : Algebra (𝓞 E) O := ((algebraMap (𝓞 E) L).codRestrict O fun x => by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
      ((RingOfIntegers.isIntegral_coe (algebraMap (𝓞 E) (𝓞 L) x)).tower_top (A := O))
    exact (congrArg (· ∈ O) hy).mp y.2).toAlgebra
  have : IsScalarTower (𝓞 E) O L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 E) O K' := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply E L K' x
  have : IsScalarTower (𝓞 E) K K' := .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply E K K' x
  have : IsTorsionFree (𝓞 E) O := Function.Injective.moduleIsTorsionFree (IsScalarTower.toAlgHom (𝓞 E) O L)
    Subtype.val_injective (map_smul _)
  let f : O ⊗[𝓞 E] K →ₐ[O] K' := Algebra.TensorProduct.lift (Algebra.ofId O K')
    (IsScalarTower.toAlgHom (𝓞 E) K K') fun _ _ => .all _ _
  have hf : ∀ (x : O) (b : K), f (x ⊗ₜ b) = x • algebraMap K K' b := fun _ _ => (Algebra.smul_def _ _).symm
  have inj : Function.Injective f := by
    have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := K)
      (IsScalarTower.toAlgHom (𝓞 E) O L).toLinearMap Subtype.val_injective
    convert (Algebra.IsPushout.equiv E L K K').injective.comp
      ((IsLocalization.moduleTensorEquiv (nonZeroDivisors (𝓞 E)) E L K).symm.injective.comp h1)
    ext x
    induction x with
    | tmul x b => exact (Algebra.IsPushout.equiv_tmul E L K K' _ _).symm
    | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
  have ran : ∀ (M : Submodule (𝓞 E) K) ψ, ψ ∈ Submodule.span O (algebraMap K K' '' M) ↔
      ∃ y, f (M.subtype.lTensor O y) = ψ := fun M ψ => by
    refine ⟨fun h => Submodule.span_le (p := LinearMap.range (f.toLinearMap ∘ₗ M.subtype.baseChange O)).2 ?_ h, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨1 ⊗ₜ ⟨b, hb⟩, (hf _ _).trans (one_smul _ _)⟩
    · rintro ⟨y, rfl⟩
      induction y with
      | tmul x b =>
        rw [LinearMap.lTensor_tmul, hf]
        exact Submodule.smul_mem _ x (Submodule.subset_span ⟨b, b.2, rfl⟩)
      | add x y hx hy => simpa only [map_add] using add_mem hx hy
  obtain ⟨x, rfl⟩ : ∃ x, f x = φ := by
    obtain ⟨y, rfl⟩ := (Algebra.IsPushout.equiv E L K K').surjective φ
    clear h
    induction y with
    | tmul a b =>
      obtain ⟨c, c0, hc⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2
        (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hc.tower_top (A := O))
      have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L K').injective
      refine ⟨y ⊗ₜ (b / c), ?_⟩
      rw [Algebra.IsPushout.equiv_tmul, hf, Algebra.smul_def, IsScalarTower.algebraMap_apply O L K', hy, zsmul_eq_mul,
        map_mul, map_div₀, map_intCast, map_intCast]
      field_simp
    | add x y hx hy =>
      obtain ⟨⟨s, hs⟩, t, ht⟩ := And.intro hx hy
      exact ⟨s + t, by rw [map_add, map_add, hs, ht]⟩
  obtain ⟨y, hy⟩ := w424054.flat N x fun i => ((ran _ _).1 (h i)).imp fun _ e => inj e
  exact (ran _ _).2 ⟨y, congrArg f hy⟩

end w439130.w893729.w052580

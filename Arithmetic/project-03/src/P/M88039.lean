module
public import P.M77610

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry TensorProduct

private lemma w587579 {F K B : Type} [Field F] [Field K] [Algebra F K] [CommRing B]
    [IsDomain B] [Algebra F B] [IsDomain (K ⊗[F] B)] :
    Algebra.trdeg K (K ⊗[F] B) ≤ Algebra.trdeg F B := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F B
  have halg := hx.isAlgebraic
  let f : B →ₐ[F] K ⊗[F] B := Algebra.TensorProduct.includeRight
  have hf : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective F K)
  let S := Algebra.adjoin K (Set.range fun i => (1 : K) ⊗ₜ[F] x i)
  have hle : (Algebra.adjoin F (Set.range x)).map f ≤ S.restrictScalars F := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    simp only [f, Algebra.TensorProduct.includeRight_apply]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hmem : ∀ c : Algebra.adjoin F (Set.range x), f (c : B) ∈ S := fun c =>
    hle (Subalgebra.mem_map.mpr ⟨(c : B), c.2, rfl⟩)
  let φ : Algebra.adjoin F (Set.range x) →+* S :=
    { toFun := fun c => ⟨f (c : B), hmem c⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f (a : B) (b : B))
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f (a : B) (b : B)) }
  have hφ : Function.Injective φ := fun a b h =>
    Subtype.ext (hf (congrArg Subtype.val h))
  have key : ∀ b : B, IsAlgebraic S ((1 : K) ⊗ₜ[F] b) := by
    intro b
    obtain ⟨p, hp, hpb⟩ := halg.isAlgebraic b
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
    have : Polynomial.aeval ((1 : K) ⊗ₜ[F] b) (p.map φ) = f (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def,
        ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
      rfl
    rw [this, hpb, map_zero]
  have w264725 : Algebra.IsAlgebraic S (K ⊗[F] B) := by
    constructor
    intro p
    induction p using TensorProduct.inductionOn with
    | tmul c b =>
      have : c ⊗ₜ[F] b = algebraMap S (K ⊗[F] B) (algebraMap K S c) * ((1 : K) ⊗ₜ[F] b) := by
        rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        simp
      rw [this]
      exact (isAlgebraic_algebraMap _).mul (key b)
    | add p q hp hq => exact hp.add hq
  calc Algebra.trdeg K (K ⊗[F] B) ≤ Cardinal.mk (Set.range fun i => (1 : K) ⊗ₜ[F] x i) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk K _
    _ ≤ Cardinal.mk ι := Cardinal.mk_range_le
    _ = Algebra.trdeg F B := hx.cardinalMk_eq_trdeg

private def w364995 {F : Type} [Field F] (A : w864268 F) (W : A.toOver.left.Opens)
    [Nonempty W] :
    letI := A.w574930 W
    Γ(A.toOver.left, W) →ₐ[F] A.v777681 :=
  letI := A.w574930 W
  { (A.toOver.left.germToFunctionField W).hom with
    commutes' := fun a => by
      change ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
        A.toOver.left.presheaf.map (homOfLE le_top).op ≫
          A.toOver.left.germToFunctionField W).hom a = _
      rw [Scheme.germToFunctionField, TopCat.Presheaf.germ_res]
      rfl }

theorem w678005 : w089026 := by
  intro w536068 hdim F _ A σ W hW w752705
  let := σ.toAlgebra
  let := A.w574930 W
  have := w536068 F A σ W hW w752705
  have hinj : Function.Injective (w364995 A W) :=
    A.toOver.left.germToFunctionField_injective W
  have : IsDomain Γ(A.toOver.left, W) := hinj.isDomain (w364995 A W).toRingHom
  calc Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ Algebra.trdeg F Γ(A.toOver.left, W) :=
        w587579
    _ ≤ Algebra.trdeg F A.v777681 := trdeg_le_of_injective _ hinj
    _ ≤ A.dim := hdim F A

end w439130.w611278

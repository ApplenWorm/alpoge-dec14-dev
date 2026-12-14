module
public import P.M54019
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w328444
open MvPolynomial Module
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w838961 [CharZero k] {ω : w473788 ρ} (hω : ω.v862333)
    {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.w402805 o ξ)
    (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hpos : 0 < finrank K (KaehlerDifferential E K))
    (hrank : finrank E (Submodule.span E (Set.range fun a =>
      ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l))) =
      finrank K (KaehlerDifferential E K)) :
    w405644 (fun (D : Derivation E K K) a => ω.v080867 a o ξ D) fun _ => True := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set θ : Fin ω.g → KaehlerDifferential E K := fun a =>
    ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l) with w606571
  have hcomp : ∀ (f : KaehlerDifferential E K →ₗ[K] K) x,
      f.compDer (KaehlerDifferential.D E K) x = f (KaehlerDifferential.D E K x) := fun _ _ => rfl
  have w280004 : ∀ (f : KaehlerDifferential E K →ₗ[K] K) a,
      f (θ a) = ω.v080867 a o ξ (f.compDer (KaehlerDifferential.D E K)) := by
    intro f a
    simp only [w606571, map_sum, map_smul, smul_eq_mul, w473788.v080867, hcomp, aeval_map_algebraMap]
  have halg : ∀ x : K, IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) x := fun x => by
    have hm : x ∈ IntermediateField.adjoin E (Set.range ξ) := hadj ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨x, hm⟩ : IntermediateField.adjoin E (Set.range ξ))
  have w300391 : Submodule.span K (Set.range θ) = ⊤ := by
    by_contra w713276
    obtain ⟨f, w029106, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 w713276)
    apply w029106
    have hD : ∀ l, f (KaehlerDifferential.D E K (ξ l)) = 0 := by
      have := hω K o ξ hξ ((f.compDer (KaehlerDifferential.D E K)).restrictScalars k) fun a => by
        show ω.v080867 a o ξ (f.compDer (KaehlerDifferential.D E K)) = 0
        rw [← w280004]
        exact hf (Submodule.subset_span ⟨a, rfl⟩)
      exact this
    have w264725 : ∀ x, f (KaehlerDifferential.D E K x) = 0 := fun x =>
      w671996.w715105 (f.compDer (KaehlerDifferential.D E K)) (S := Set.range ξ)
        (by rintro _ ⟨l, rfl⟩; exact hD l) (halg x)
    exact LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation E K) fun x => by simpa using w264725 x
  haveI : Module.Finite K (KaehlerDifferential E K) := Module.finite_of_finrank_pos hpos
  haveI : FiniteDimensional E (Submodule.span E (Set.range θ)) :=
    FiniteDimensional.span_of_finite E (Set.finite_range θ)
  set m := finrank K (KaehlerDifferential E K) with hm
  let b : Basis (Fin m) E (Submodule.span E (Set.range θ)) := Module.finBasisOfFinrankEq E _ hrank
  let e : Fin m → Fin ω.g → E := fun j a => b.repr ⟨θ a, Submodule.subset_span ⟨a, rfl⟩⟩ j
  let v : Fin m → KaehlerDifferential E K := fun j => (b j : KaehlerDifferential E K)
  have w212091 : ∀ a, θ a = ∑ j, algebraMap E K (e j a) • v j := by
    intro a
    have := congrArg Subtype.val (b.sum_repr ⟨θ a, Submodule.subset_span ⟨a, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    conv_lhs => rw [← this]
    simp only [algebraMap_smul, e, v]
  have w357828 : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← w300391, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [w212091 a]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hli : LinearIndependent K v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank w357828.ge (by simp [hm])
  haveI : Nonempty (Fin m) := ⟨⟨0, hpos⟩⟩
  let w892533 : Basis (Fin m) K (KaehlerDifferential E K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hm])
  have hw : ∀ f : KaehlerDifferential E K →ₗ[K] K,
      (fun a => ω.v080867 a o ξ (f.compDer (KaehlerDifferential.D E K))) =
        ∑ j, f (v j) • fun a => algebraMap E K (e j a) := by
    intro f
    funext a
    rw [← w280004, w212091 a, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨m, e, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨D, -, rfl⟩
    have hDf : D = D.liftKaehlerDifferential.compDer (KaehlerDifferential.D E K) := by
      ext x
      exact (D.liftKaehlerDifferential_comp_D x).symm
    rw [hDf]
    beta_reduce
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro ht
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 ht
    refine ⟨(w892533.constr K c).compDer (KaehlerDifferential.D E K), trivial, ?_⟩
    beta_reduce
    rw [hw]
    refine Finset.sum_congr rfl fun j _ => ?_
    have w361038 : v j = w892533 j := by simp [w892533]
    rw [w361038, Basis.constr_basis]

end w387988.w430892.w328444

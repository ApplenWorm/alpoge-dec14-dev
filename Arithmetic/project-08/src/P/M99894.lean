module
public import P.M78556
public import P.M55338

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 Matrix
open scoped MatrixGroups Classical

namespace w173896

variable {p : ℕ} [Fact p.Prime]

theorem w377434 {M : Type*} [AddCommMonoid M] {H : Subgroup SL(2, ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ H) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ Finset.univ.filter (· ∈ H), h (n * g) = ∑ n ∈ Finset.univ.filter (· ∈ H), h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn hg)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn (H.inv_mem hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)

end w173896

open w412279 w173896 in
theorem w373758 : w439130.v262029.v131027.w173896 := by
  intro F _ _ p _ ρ H ι f ζ hW hζ hσ
  have hprim : IsPrimitiveRoot ζ p := w895940 ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with w423438
  choose c w982931 hc using w752993 (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ Finset.univ.filter (· ∈ H), ∑ y, (∏ i, c m (x i) (y i)) * h y
  have w512847 : ∀ h x, ι (Z h x) =
      ∑ m ∈ Finset.univ.filter (· ∈ H), w849359 ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, w849359, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ w807033 x
    have w617200 : ∀ a ∈ K, σ a = a := fun a ha =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp w807033 a ha
    obtain ⟨g, w429106, hfg⟩ := hσ σ (w617200 ζ (IntermediateField.mem_adjoin_simple_self F ζ))
    have w504167 : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => w617200 _ (w982931 _ _ _)
    apply ι.injective
    rw [w504167, w512847, w512847]
    simp_rw [hfg]
    rw [show (fun y => w849359 ρ g (fun y => ι (f y)) y) = w849359 ρ g (fun y => ι (f y)) from rfl]
    simp_rw [w804761]
    exact w377434 w429106 (fun m => w849359 ρ m (fun y => ι (f y)) x)
  have hmem : ∀ x, Z f x ∈ K := by
    intro x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ' => hfix σ hσ' x
  have : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨K, inferInstance, NumberField.of_module_finite F K, inferInstance,
    ι.comp (algebraMap K (AlgebraicClosure F)), fun x => ⟨Z f x, hmem x⟩,
    hprim.intermediateField_adjoin_isCyclotomicExtension F, fun a => rfl, fun x => ?_⟩
  show ι (Z f x) = _
  rw [w512847]
  simp only [w082244, Finset.sum_apply]

end w439130.v262029.v131027

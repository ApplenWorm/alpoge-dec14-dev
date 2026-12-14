import P.M55303

noncomputable section
namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry IntermediateField v861911

private theorem w559312 {L L' : Type} [Field L] [Field L'] (ψ : L →+* L') (W : ValuationSubring L') (x : L) :
    (W.comap ψ).valuation x < 1 ↔ W.valuation (ψ x) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap,
    map_inv₀, map_eq_zero]

private theorem w048368 {K L K' L' : Type} [Field K] [Field L] [Algebra K L] [Field K'] [Field L'] [Algebra K' L']
    {σ : K →+* K'} {ψ : L →+* L'} (c : ψ.comp (algebraMap K L) = (algebraMap K' L').comp σ) {s : Set L} {s' : Set L'}
    (h : adjoin K s = ⊤) (h' : adjoin K' (Set.range ψ) = ⊤) (m : Set.MapsTo ψ s s') : adjoin K' s' = ⊤ := by
  refine eq_top_iff.2 (h' ▸ adjoin_le_iff.2 (Set.range_subset_iff.2 fun x => ?_))
  refine (Subfield.closure_le (t := (adjoin K' s').toSubfield.comap ψ)).2 ?_ (h ▸ mem_top : x ∈ adjoin K s)
  rintro y (⟨a, rfl⟩ | hy)
  exacts [(congrArg (· ∈ adjoin K' s') (RingHom.congr_fun c a)).mpr ((adjoin K' s').algebraMap_mem (σ a)),
    subset_adjoin _ _ (m hy)]

private theorem w323089 {L L' : Type} [Field L] [Field L'] (ψ : L →+* L') (W : ValuationSubring L) :
    ∃ W' : ValuationSubring L', W'.comap ψ = W := by
  obtain ⟨W', h, l⟩ := IsLocalRing.exists_factor_valuationRing (ψ.comp W.subtype)
  refine ⟨W', le_antisymm (fun x hx => (W.mem_or_inv_mem x).elim id fun i => ?_) fun x hx => h ⟨x, hx⟩⟩
  rcases eq_or_ne x 0 with rfl | x0
  · exact zero_mem _
  obtain ⟨y, hy⟩ := (l.map_nonunit ⟨_, i⟩ (.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext (by simp [x0])))).exists_right_inv
  exact (inv_mul_eq_one₀ x0).1 (congrArg Subtype.val hy) ▸ y.2

private theorem w630803 {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}
    (h : Over K W) {y : L} (a : IsAlgebraic K y) : y ∈ W := by
  let := ((algebraMap K L).codRestrict W h).toAlgebra
  have : IsScalarTower K W L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (a.isIntegral.tower_top (A := W))
  exact x.2

theorem w982811 : w428438 := fun b v r Φ n K L _ _ _ _ q W p h m k N z G a ⟨hz, t, hW⟩ hG ha α
    ⟨g, hg⟩ => by
  obtain ⟨L', _, _, _, _, _, _, top⟩ := b.w896615 K L (AlgebraicClosure K)
  choose W' e using fun j => w323089 (algebraMap L L') (W j)
  have c : (algebraMap L L').comp (algebraMap K L) = (algebraMap _ L').comp (algebraMap K (AlgebraicClosure K)) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have t' : Transcendental (AlgebraicClosure K) (algebraMap L L' (z 0)) := fun c =>
    t ((isAlgebraic_algebraMap_iff (algebraMap L L').injective).1 (c.restrictScalars K))
  have h' := v Φ n K L q W p h _ L' _ _ W' c top ⟨_, t'⟩ fun j => ⟨fun x => w630803 (K := K) (fun y => by
    rw [IsScalarTower.algebraMap_apply K L, ← ValuationSubring.mem_comap, e]; exact (h.w312409 j).1 y)
      (Algebra.IsAlgebraic.isAlgebraic x).algebraMap, e j⟩
  refine (r Φ n _ L' _ W' _ h' inferInstance m ((algebraMap K _).comp k.subtype).fieldRange N (algebraMap L L' ∘ z)
    (G.map (algebraMap K _)) (algebraMap K _ ∘ a) ⟨⟨w048368 c hz.1 top fun _ ⟨i, hi⟩ => ⟨i, congrArg _ hi⟩,
      fun c => hz.2.1 (MvPolynomial.map_injective _ (algebraMap K _).injective (c.trans (map_zero _).symm)), ?_,
      (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hz.2.2.2⟩, t', fun j => (hW j).imp
        (fun c => by rwa [← e j] at c) fun l => ?_⟩ (fun i => ⟨⟨_, hG i⟩, (G.coeff_map (algebraMap K _) i).symm⟩)
    (fun j => ⟨⟨_, ha j⟩, rfl⟩) _
    ⟨g, (((b.w253152 Φ.X K (p 0)).2.2 _ _).2 g _).2 ⟨α, hg, rfl⟩⟩).of_ringHom_of_comp_eq
      _ _ (RingHom.rangeRestrictField_bijective _).2 (algebraMap K _).injective rfl
  · rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_algebraMap_apply, hz.2.2.1, map_zero]
  · rw [← e j, w559312, map_sub] at l
    exact (RingHom.congr_fun c (a j) : algebraMap L L' _ = algebraMap _ L' _) ▸ l

end w439130.w285463.v296206

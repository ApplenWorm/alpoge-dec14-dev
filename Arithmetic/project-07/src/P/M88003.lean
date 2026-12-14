module
public import P.M78959

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial IntermediateField

namespace w237508

abbrev w438036 (G : ℚ[X][X]) : (FractionRing ℚ[X])[X] := G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))

abbrev w266837 (G : ℚ[X][X]) : AdjoinRoot (w438036 G) := algebraMap ℚ[X] _ X

theorem w682752 {G : ℚ[X][X]} (hG : Irreducible G) (hpos : 0 < G.natDegree) :
    Irreducible (w438036 G) :=
  (hG.isPrimitive hpos.ne').irreducible_iff_irreducible_map_fraction_map.mp hG

theorem w354715 (G : ℚ[X][X]) (p : ℚ[X]) : aeval (w266837 G) p = algebraMap ℚ[X] _ p := by
  rw [w266837, aeval_algebraMap_apply, aeval_X_left_apply]


theorem w936637 (G : ℚ[X][X]) [Fact (Irreducible (w438036 G))] : Transcendental ℚ (w266837 G) := by
  have hinj : Function.Injective (algebraMap ℚ[X] (AdjoinRoot (w438036 G))) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (w438036 G))]
    exact (algebraMap (FractionRing ℚ[X]) _).injective.comp (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [w266837, transcendental_algebraMap_iff hinj]
  exact transcendental_X ℚ

theorem w429046 (G : ℚ[X][X]) :
    G.eval₂ (aeval (w266837 G) : ℚ[X] →ₐ[ℚ] _).toRingHom (AdjoinRoot.root (w438036 G)) = 0 := by
  have h : (aeval (w266837 G) : ℚ[X] →ₐ[ℚ] _).toRingHom =
      (AdjoinRoot.of (w438036 G)).comp (algebraMap ℚ[X] (FractionRing ℚ[X])) := by
    ext p
    · exact DFunLike.congr_fun (RingHom.ext_rat _ _) p
    · simp [w266837, IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (w438036 G))]
  rw [h, ← eval₂_map, AdjoinRoot.eval₂_root]

theorem w424367 (G : ℚ[X][X]) [Fact (Irreducible (w438036 G))] (z : AdjoinRoot (w438036 G)) :
    z ∈ ℚ⟮w266837 G⟯ ↔ ∃ f, algebraMap (FractionRing ℚ[X]) _ f = z := by
  constructor
  · intro hz
    have hle : ℚ⟮w266837 G⟯ ≤ (IsScalarTower.toAlgHom ℚ (FractionRing ℚ[X]) (AdjoinRoot (w438036 G))).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨algebraMap ℚ[X] _ X,
        (IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (w438036 G)) X).symm⟩
    exact hle hz
  · rintro ⟨f, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective ℚ[X] f
    have hmem (p : ℚ[X]) : algebraMap (FractionRing ℚ[X]) (AdjoinRoot (w438036 G))
        (algebraMap ℚ[X] _ p) ∈ ℚ⟮w266837 G⟯ := by
      rw [← IsScalarTower.algebraMap_apply, ← w354715]
      exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ (w266837 G))
    rw [map_div₀]
    exact div_mem (hmem a) (hmem b)

theorem w505763 (G : ℚ[X][X]) [Fact (Irreducible (w438036 G))] :
    G.natDegree = Module.finrank ℚ⟮w266837 G⟯ (AdjoinRoot (w438036 G)) := by
  let i : FractionRing ℚ[X] ≃+* ℚ⟮w266837 G⟯ := RingEquiv.ofBijective
    ((algebraMap (FractionRing ℚ[X]) _).codRestrict ℚ⟮w266837 G⟯
      fun f => (w424367 G _).mpr ⟨f, rfl⟩)
    ⟨fun f g h => (algebraMap (FractionRing ℚ[X]) (AdjoinRoot (w438036 G))).injective
      (congrArg Subtype.val h),
     fun z => by
      obtain ⟨f, hf⟩ := (w424367 G z).mp z.2
      exact ⟨f, Subtype.ext hf⟩⟩
  have w713276 : w438036 G ≠ 0 := (Fact.out : Irreducible (w438036 G)).ne_zero
  rw [← Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) (RingHom.ext fun _ => rfl),
    (AdjoinRoot.powerBasis w713276).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))]

theorem w477668 (G : ℚ[X][X]) [Fact (Irreducible (w438036 G))] :
    ℚ⟮w266837 G, AdjoinRoot.root (w438036 G)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => AdjoinRoot.induction_on _ z fun p => ?_
  have hcoeff (f : FractionRing ℚ[X]) : algebraMap (FractionRing ℚ[X]) _ f ∈
      ℚ⟮w266837 G, AdjoinRoot.root (w438036 G)⟯ :=
    adjoin.mono ℚ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      ((w424367 G _).mpr ⟨f, rfl⟩)
  have w432456 : AdjoinRoot.root (w438036 G) ∈ ℚ⟮w266837 G, AdjoinRoot.root (w438036 G)⟯ :=
    subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hcoeff _) (pow_mem w432456 _)

end w237508

open w237508 in
theorem w036865 : w237508 := by
  intro G hG hpos
  have : Fact (Irreducible (w438036 G)) := ⟨w682752 hG hpos⟩
  exact ⟨AdjoinRoot (w438036 G), inferInstance, inferInstance, w266837 G, AdjoinRoot.root (w438036 G),
    { transcendental := w936637 G
      adjoin_eq := w477668 G
      root := w429046 G
      natDegree_pos := hpos
      natDegree_eq := w505763 G }⟩

end w439130.w979832.w569116

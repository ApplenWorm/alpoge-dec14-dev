module
public import P.M50386

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open Dual IsLocalRing Polynomial w200342 w209940
open scoped NNReal

namespace w882074
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E] [Algebra w687479 Ω]
  (s : w267866) (w : Valuation Ω ℝ≥0) (a : F →ₐ[w687479] Ω) (b : E →ₐ[w687479] Ω)

theorem w733562 {k K Y : Type} [Field k] [Field K] [Field Y] [Algebra k K] [Algebra K Y]
    [Algebra k Y] [IsScalarTower k K Y] (S : Set Y) {y : Y} (h : IsAlgebraic (Algebra.adjoin k S) y) :
    IsAlgebraic (Algebra.adjoin K S) y := by
  have hle : Algebra.adjoin k S ≤ (Algebra.adjoin K S).restrictScalars k :=
    Algebra.adjoin_le fun z hz => (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin hz)
  let φ : Algebra.adjoin k S →+* Algebra.adjoin K S :=
    { toFun := fun z => ⟨z, (Subalgebra.mem_restrictScalars k).1 (hle z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (Algebra.adjoin k S) (Algebra.adjoin K S) := φ.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k S) (Algebra.adjoin K S) Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.extendScalars fun z z' hz => Subtype.ext (show (z : Y) = z' from congrArg Subtype.val hz)

theorem w875143 {K Y : Type} [Field K] [Field Y] [Algebra K Y] {g : ℕ}
    (u t : Fin g → Y) (hu : AlgebraicIndependent K u)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range t)) (u i)) : AlgebraicIndependent K t := by
  set M := AlgebraicIndependent.matroid K Y
  have hI : M.Indep (Set.range u) :=
    AlgebraicIndependent.matroid_indep_iff.2 ((algebraicIndependent_subtype_range hu.injective).2 hu)
  have w682047 : Set.range u ⊆ M.closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact halg i
  have h3 : (Set.range u).encard ≤ M.eRk (Set.range t) := by
    rw [← Matroid.eRk_closure_eq]
    exact hI.encard_le_eRk_of_subset w682047
  have hu' : (Set.range u).encard = (Set.univ : Set (Fin g)).encard := by
    rw [← Set.image_univ]
    exact hu.injective.encard_image _
  have ht' : (Set.univ.image t).encard ≤ (Set.univ : Set (Fin g)).encard := Set.encard_image_le _ _
  rw [Set.image_univ] at ht'
  have h4 := M.eRk_le_encard (Set.range t)
  have hfin : (Set.univ : Set (Fin g)).encard ≠ ⊤ := Set.encard_ne_top_iff.2 Set.finite_univ
  have heq : (Set.range t).encard = (Set.univ : Set (Fin g)).encard := le_antisymm ht' (hu' ▸ h3.trans h4)
  have hrk : M.eRk (Set.range t) = (Set.range t).encard := le_antisymm h4 (heq ▸ hu' ▸ h3)
  have hS : M.Indep (Set.range t) := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range t)).2 hrk
  have hinj : Function.Injective t := by
    rw [← Set.injOn_univ]
    refine Set.Finite.injOn_of_encard_image_eq Set.finite_univ ?_
    rw [Set.image_univ]
    exact heq
  exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1 hS)

theorem w997221 (w468990 : w603703) (hW : v767183 s w) (g : ℕ) (T : Fin g → F)
    (hch : w392972 s g (w578634 w a)) (hG : w204336 b w (a ∘ T)) : v810589 s w a b := by
  obtain ⟨w268332, w236722⟩ := hch
  have hcF := w715518 s w a hW
  have w613851 := w715518 s w b hW
  letI w768789 : Algebra (w313526 s) (ResidueField (w578634 w a).valuationSubring) := w564751 s (w578634 w a) hcF
  letI w616722 : Algebra (w313526 s) (ResidueField w.valuationSubring) := w564751 s w hW.1
  letI w680519 : Algebra (ResidueField (w578634 w b).valuationSubring) (ResidueField w.valuationSubring) :=
    w257377 w (b : E →+* Ω)
  letI iK : Algebra (w313526 s) (ResidueField (w578634 w b).valuationSubring) := w564751 s (w578634 w b) w613851
  haveI : IsScalarTower (w313526 s) (ResidueField (w578634 w b).valuationSubring)
      (ResidueField w.valuationSubring) := IsScalarTower.of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    change residue _ (w031559 s w hW.1 c) = residue _ (w405309 w (b : E →+* Ω) (w031559 s (w578634 w b) w613851 c))
    congr 1
    exact Subtype.ext (b.commutes c).symm
  haveI := w477646 s
  let a' : ResidueField (w578634 w a).valuationSubring →ₐ[w313526 s] ResidueField w.valuationSubring :=
    { ResidueField.map (w405309 w (a : F →+* Ω)) with
      commutes' := fun c => by
        obtain ⟨c, rfl⟩ := residue_surjective c
        change residue _ (w405309 w (a : F →+* Ω) (w031559 s (w578634 w a) hcF c)) = residue _ (w031559 s w hW.1 c)
        congr 1
        exact Subtype.ext (a.commutes c) }
  have ha' : ∀ (y : F) (hy : w578634 w a y ≤ 1), a' (residue _ ⟨y, hy⟩) = residue _ ⟨a y, hy⟩ :=
    fun y hy => ResidueField.map_residue _ _
  have w758459 : ∀ i, w578634 w a (w268332 i) ≤ 1 := w236722.frame.mem
  set w525304 := w783352 (w578634 w a) w268332 w758459
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin (w313526 s) (Set.range w525304))
      (ResidueField (w578634 w a).valuationSubring) := ⟨fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective y
    obtain ⟨q, hq, h0, h1⟩ := w236722.w346957 x hx
    exact w997893 s (w578634 w a) hcF w268332 w758459 w236722.w290733 hx q
      (fun i => (Subfield.closure_le (t := (IntermediateField.adjoin w687479 (Set.range w268332)).toSubfield).2
        (IntermediateField.subset_adjoin w687479 _) (hq i).1)) (fun i => (hq i).2) h0 h1⟩
  have w553500 : ∀ i, w (a (T i)) ≤ 1 := fun i => by
    letI := (b : E →+* Ω).toAlgebra
    have h := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton] at h
    simp at h
    exact h.le
  have hind := w879652 w (b : E →+* Ω) (a ∘ T) w553500 hG
  have w068194 : ∀ i, w ((a ∘ w268332) i) ≤ 1 := w758459
  have w350062 : w549286 s.v w (a ∘ w268332) := fun P => by
    have h := w236722.w290733 P
    change w (a (MvPolynomial.aeval w268332 P)) = _ at h
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h
  have hres : w783352 w (a ∘ w268332) w068194 = a' ∘ w525304 := funext fun j => (ha' (w268332 j) (w758459 j)).symm
  have halg : ∀ i, IsAlgebraic (Algebra.adjoin (ResidueField (w578634 w b).valuationSubring)
      (Set.range (a' ∘ w525304))) (w783352 w (a ∘ T) w553500 i) := fun i => by
    obtain ⟨q, hq, h0, h1⟩ := w236722.w346957 (T i) (w553500 i)
    have w005232 : Subfield.closure (Set.range w268332) ≤
        (IntermediateField.adjoin w687479 (Set.range (a ∘ w268332))).toSubfield.comap (a : F →+* Ω) :=
      Subfield.closure_le.2 fun _ ⟨j, hj⟩ => hj ▸ IntermediateField.subset_adjoin w687479 _ ⟨j, rfl⟩
    have he : ∀ p : F[X], (p.map (a : F →+* Ω)).eval (a (T i)) = a (p.eval (T i)) := fun p => by
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_hom (a : F →+* Ω) (T i)
    have hs := w997893 s w hW.1 (a ∘ w268332) w068194 w350062 (x := a (T i)) (w553500 i) (q.map (a : F →+* Ω))
      (fun j => by rw [Polynomial.coeff_map]; exact w005232 (hq j).1) (fun j => by rw [Polynomial.coeff_map]; exact (hq j).2)
      (by rw [he]; exact h0) (by rw [Polynomial.derivative_map, he]; exact h1)
    rw [hres] at hs
    exact w733562 (k := w313526 s) _
      ((IntermediateField.isAlgebraic_adjoin_iff).1 hs.isIntegral.isAlgebraic)
  have w466677 : AlgebraicIndependent (ResidueField (w578634 w b).valuationSubring) (a' ∘ w525304) :=
    w875143 _ _ hind halg
  have hdis := w468990 (w313526 s) (ResidueField (w578634 w a).valuationSubring) (ResidueField (w578634 w b).valuationSubring)
    (ResidueField w.valuationSubring) a' g w525304 hsep w466677
  refine w557124 s w a b hW fun n x h1 hli => ?_
  have h2 := hdis n (w783352 (w578634 w a) x h1) hli
  convert h2 using 1
  exact funext fun i => (ha' (x i) (h1 i)).symm

end w882074

public theorem w997513 : w810256 := by
  intro _ w468990 F E Ω _ _ _ _ _ _ a b s w hW g T hch hG
  exact w882074.w997221 s w a b w468990 hW g T hch hG

end w439130.w611278.w561494

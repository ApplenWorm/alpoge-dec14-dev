module
public import P.M66351
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open IsLocalRing Polynomial w439130.w611278.Dual w284661
open scoped NNReal

public theorem w262162 : w997902 → w941874 → w497107 → w725435 := by
  intro k w282145 w544230 _ K _ J _ s w w268332 E M w568790 hE w802460 hM F _ _ g x₀ ζ hx₀ hζ w875972
  classical
  obtain ⟨w107972, T, hB, hG⟩ := w544230 K J s w w268332 E M w568790 hE w802460 hM F g x₀ ζ hx₀ hζ w875972
  set v : Valuation F ℝ≥0 := w.comap ζ with w826706
  set u : Valuation K ℝ≥0 := v.comap (algebraMap K F) with w657862
  have hc : ∀ c, v (algebraMap K F c) = u c := fun _ => rfl
  have hwc : ∀ c, w (algebraMap w687479 ℂ c) = s.v c := ((w282145 s J).2 w w268332 w568790).2.1
  have hu : ∀ c, u c = s.v (algebraMap K w687479 c) := fun c => by
    rw [← hwc]
    exact congrArg w (RingHom.congr_fun hζ c)
  have hlt : v (s.p : F) < 1 := by
    rw [← map_natCast (algebraMap K F), hc, hu, map_natCast]
    exact s.lt
  have hfix : ∀ c, u c ≤ 1 → ∃ n : ℕ, 0 < n ∧ u (c ^ s.p ^ n - c) < 1 := fun c hc1 => by
    rw [hu] at hc1
    obtain ⟨n, hn, h⟩ := (k.w179966 s).2.1 _ hc1
    exact ⟨n, hn, by rwa [hu, map_sub, map_pow]⟩
  have hT : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at this
    rw [this]
    exact Finset.sup_le fun d _ => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  have := w498268 u v hc s.prime hlt hfix
  have := w789853 v s.prime hlt
  have hind := w199302 u v hc T hT hG
  have := w402977 u v hc T hT hB hG
  have w802162 : IsTranscendenceBasis (w283887 u v hc) (w783352 v T hT) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have : Algebra.EssFiniteType (w283887 u v hc) (ResidueField v.valuationSubring) := by
    have : Algebra.EssFiniteType (w283887 u v hc)
        (IntermediateField.adjoin (w283887 u v hc) (Set.range (w783352 v T hT))) :=
      IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image (w783352 v T hT), by simp⟩
    exact Algebra.EssFiniteType.comp (w283887 u v hc)
      (IntermediateField.adjoin (w283887 u v hc) (Set.range (w783352 v T hT))) _
  obtain ⟨S, hS, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (w283887 u v hc)
    (ResidueField v.valuationSubring)
  have hcard : Fintype.card S = g := by
    have := hS.lift_cardinalMk_eq w802162
    simpa using this
  let e : Fin g ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  choose z hz using fun i : Fin g => residue_surjective ((e i : S) : ResidueField v.valuationSubring)
  let T' : Fin g → F := fun i => (z i : F)
  have hT' : ∀ i, v (T' i) ≤ 1 := fun i => (z i).2
  have hres : w783352 v T' hT' = fun i => ((e i : S) : ResidueField v.valuationSubring) := funext hz
  have w105903 : AlgebraicIndependent (w283887 u v hc) (w783352 v T' hT') := by
    rw [hres]
    exact hS.1.comp e e.injective
  have hG' := w181085 u v hc T' hT' w105903
  have hAI : AlgebraicIndependent K T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra w713276
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 w713276
    have h1 := hG' P
    rw [hP, map_zero] at h1
    have h2 := Finset.le_sup (f := fun d => u (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1] at h2
    exact hd ((Valuation.zero_iff u).1 (nonpos_iff_eq_zero.1 h2))
  have hB' : v359387 K T' := ((k.w625828 K F g T).2.2 hB).2.1 T' hAI
  have hsub : Subfield.closure (Set.range T') ≤ (IntermediateField.adjoin K (Set.range T')).toSubfield :=
    Subfield.closure_le.2 (IntermediateField.subset_adjoin K _)
  refine ⟨T', hB', hG', fun x => ⟨?_, fun hx => ?_⟩⟩
  · obtain ⟨c, hcx⟩ := w107972 x
    exact ⟨algebraMap K F c, IntermediateField.algebraMap_mem _ c, hcx⟩
  obtain ⟨y, w964859⟩ : ∃ y, residue v.valuationSubring (⟨x, hx⟩ : v.valuationSubring) = y := ⟨_, rfl⟩
  let A : Subfield (ResidueField v.valuationSubring) := Subfield.closure (Set.range (w783352 v T' hT'))
  have : CharP A s.p := w332657 v s.prime hlt A
  let B : IntermediateField A (ResidueField v.valuationSubring) :=
    IntermediateField.adjoin A (Set.range (algebraMap (w283887 u v hc) (ResidueField v.valuationSubring)))
  have hAB : Algebra.IsSeparable A B := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, hn, hw⟩ := w971062 u v hc hfix w w.2
    refine Polynomial.Separable.of_dvd (galois_poly_separable s.p (s.p ^ n) (dvd_pow_self _ hn.ne'))
      (minpoly.dvd A _ ?_)
    rw [map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    exact hw
  have hle : ∀ a ∈ IntermediateField.adjoin (w283887 u v hc) (S : Set (ResidueField v.valuationSubring)),
      a ∈ B := by
    intro a ha
    have ha' : a ∈ (IntermediateField.adjoin (w283887 u v hc)
      (S : Set (ResidueField v.valuationSubring))).toSubfield := ha
    rw [IntermediateField.adjoin_toSubfield] at ha'
    refine (Subfield.closure_le (t := B.toSubfield)).2 ?_ ha'
    rintro w (⟨u, rfl⟩ | hw)
    · exact IntermediateField.subset_adjoin A _ ⟨u, rfl⟩
    · have hw' : w = w783352 v T' hT' (e.symm ⟨w, hw⟩) := by
        rw [hres]
        simp
      rw [hw']
      exact B.algebraMap_mem ⟨_, Subfield.subset_closure ⟨_, rfl⟩⟩
  have hBK : Algebra.IsSeparable B (ResidueField v.valuationSubring) := ⟨fun w =>
    w182343 ((algebraMap (IntermediateField.adjoin (w283887 u v hc)
      (S : Set (ResidueField v.valuationSubring))) (ResidueField v.valuationSubring)).codRestrict B
        fun a => hle a a.2) (fun _ => rfl) (Algebra.IsSeparable.isSeparable _ w)⟩
  have : Algebra.IsSeparable A (ResidueField v.valuationSubring) := Algebra.IsSeparable.trans A B _
  have hy : IsSeparable A y := Algebra.IsSeparable.isSeparable A y
  have hm0 : aeval y (minpoly A y) = 0 := minpoly.aeval A y
  have hm1 : aeval y (derivative (minpoly A y)) ≠ 0 := hy.aeval_derivative_ne_zero hm0
  choose ℓ w482188 w302672 using fun i : ℕ => w752429 v T' hT'
    ((minpoly A y).coeff i : ResidueField v.valuationSubring) ((minpoly A y).coeff i).2
  let w199858 : (v.valuationSubring)[X] := ∑ i ∈ (minpoly A y).support, monomial i (ℓ i)
  have w686118 : ∀ n, w199858.coeff n = if n ∈ (minpoly A y).support then ℓ n else 0 := by
    intro n
    simp [w199858, Polynomial.coeff_monomial]
  have w157193 : w199858.map (residue v.valuationSubring) = (minpoly A y).map (algebraMap A _) := by
    ext n
    rw [coeff_map, coeff_map, w686118]
    split_ifs with h
    · exact w302672 n
    · rw [map_zero, Polynomial.notMem_support_iff.1 h, map_zero]
  have w000881 : ∀ p : (v.valuationSubring)[X], residue v.valuationSubring (p.eval ⟨x, hx⟩) =
      (p.map (residue v.valuationSubring)).eval y := fun p => by
    rw [eval_map, ← w964859, eval₂_at_apply]
  have hcoe : ∀ p : (v.valuationSubring)[X], (p.map v.valuationSubring.subtype).eval x =
      ((p.eval ⟨x, hx⟩ : v.valuationSubring) : F) := fun p => by
    rw [eval_map]
    exact eval₂_at_apply v.valuationSubring.subtype (⟨x, hx⟩ : v.valuationSubring)
  refine ⟨w199858.map v.valuationSubring.subtype, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_map, w686118]
    split_ifs
    · exact hsub (w482188 i)
    · rw [map_zero]
      exact zero_mem _
  · rw [coeff_map]
    exact (w199858.coeff i).2
  · rw [hcoe, ← w284661.v802981, w000881, w157193, eval_map_algebraMap]
    exact hm0
  · rw [derivative_map, hcoe]
    refine w498555 v _ ?_
    rw [w000881, ← derivative_map, w157193, derivative_map, eval_map_algebraMap]
    exact hm1


end w439130.w611278.v274497

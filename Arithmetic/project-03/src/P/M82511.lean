module
public import P.M05702
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
namespace w439130.w611278.Dual.w209940
open IsLocalRing Polynomial
open scoped NNReal

section
variable {F : Type} [Field F] [Algebra w687479 F] (s : w267866) (v : Valuation F ℝ≥0)
  (hc : ∀ c, v (algebraMap w687479 F c) = s.v c)

include hc in
theorem w789853 : CharP (ResidueField v.valuationSubring) s.p := by
  refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
  rw [← map_natCast (residue v.valuationSubring), v802981]
  have : ((s.p : v.valuationSubring) : F) = algebraMap w687479 F s.p := by simp
  rw [this, hc]
  exact s.lt

include hc in
theorem w332657 (L : Subfield (ResidueField v.valuationSubring)) : CharP L s.p := by
  haveI := w789853 s v hc
  refine (CharP.charP_iff_prime_eq_zero s.prime).2 ((algebraMap L (ResidueField v.valuationSubring)).injective ?_)
  rw [map_natCast, map_zero]
  exact CharP.cast_eq_zero _ _

theorem w971062 (hfix : ∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1)
    (y : ResidueField v.valuationSubring) (hy : y ∈ w283887 s v hc) : ∃ n : ℕ, 0 < n ∧ y ^ s.p ^ n = y := by
  obtain ⟨c, rfl⟩ := (w090316 s v hc).1 hy
  obtain ⟨n, hn, hlt⟩ := hfix c c.2
  refine ⟨n, hn, ?_⟩
  have h0 : residue v.valuationSubring (w031559 s v hc (c ^ s.p ^ n - c)) = 0 := by
    rw [v802981, w205005, hc]
    push_cast
    exact hlt
  rw [map_sub, map_pow, map_sub, map_pow] at h0
  exact sub_eq_zero.1 h0

theorem w498268 (hfix : ∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) :
    PerfectField (w283887 s v hc) := by
  haveI := w789853 s v hc
  haveI : CharP (w283887 s v hc) s.p := w332657 s v hc _
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : ExpChar (w283887 s v hc) s.p := ExpChar.prime s.prime
  haveI : PerfectRing (w283887 s v hc) s.p := PerfectRing.ofSurjective _ s.p fun y => by
    obtain ⟨n, hn, hy⟩ := w971062 s v hc hfix y y.2
    refine ⟨⟨(y : ResidueField v.valuationSubring) ^ s.p ^ (n - 1), pow_mem y.2 _⟩, Subtype.ext ?_⟩
    rw [frobenius_def]
    simp only [SubmonoidClass.coe_pow]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, hy]
  exact PerfectRing.toPerfectField _ s.p

theorem w182343 {L₁ L₂ K : Type} [Field L₁] [Field L₂] [Field K] [Algebra L₁ K]
    [Algebra L₂ K] (φ : L₁ →+* L₂) (hφ : ∀ a, algebraMap L₂ K (φ a) = algebraMap L₁ K a) {y : K}
    (hy : IsSeparable L₁ y) : IsSeparable L₂ y := by
  letI : Algebra L₁ L₂ := φ.toAlgebra
  haveI : IsScalarTower L₁ L₂ K := IsScalarTower.of_algebraMap_eq fun a => (hφ a).symm
  exact hy.tower_top L₂

theorem w752429 {g : ℕ} (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) (a : ResidueField v.valuationSubring)
    (ha : a ∈ Subfield.closure (Set.range (w783352 v T hT))) :
    ∃ z : v.valuationSubring, (z : F) ∈ Subfield.closure (Set.range T) ∧ residue _ z = a := by
  induction ha using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨⟨T i, hT i⟩, Subfield.subset_closure ⟨i, rfl⟩, rfl⟩
  | one => exact ⟨1, by simpa using one_mem (Subfield.closure (Set.range T)), map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, by simpa using add_mem ha hb, map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨-a, by simpa using neg_mem ha, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, by simpa using mul_mem ha hb, map_mul _ _ _⟩
  | inv x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    by_cases h0 : residue v.valuationSubring a = 0
    · exact ⟨0, by simpa using zero_mem (Subfield.closure (Set.range T)), by rw [h0, inv_zero, map_zero]⟩
    · have hu : IsUnit a := (residue_ne_zero_iff_isUnit a).1 h0
      have hmul : ((↑hu.unit⁻¹ : v.valuationSubring) : F) * (a : F) = 1 := by
        have := congrArg (fun z : v.valuationSubring => (z : F)) hu.val_inv_mul
        simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using this
      refine ⟨↑hu.unit⁻¹, ?_, ?_⟩
      · rw [eq_inv_of_mul_eq_one_left hmul]
        exact inv_mem ha
      · refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, hu.val_inv_mul, map_one]

end

end w439130.w611278.Dual.w209940

namespace w439130.w611278.Dual
open IsLocalRing Polynomial w209940
open scoped NNReal

public theorem w474954 : w220632 := by
  intro w768197 w095606 F _ _ s v g T hB hG
  classical
  have hc : ∀ c, v (algebraMap w687479 F c) = s.v c := fun c => by
    have := hG (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C] at this
    rw [this]
    by_cases h0 : c = 0
    · simp [h0]
    · refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
      · rw [MvPolynomial.coeff_C]; split_ifs <;> simp
      · simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, h0]
      · simp [MvPolynomial.coeff_C]
  have hT : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at this
    rw [this]
    exact Finset.sup_le fun d _ => by rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  obtain ⟨-, hfix, -, -⟩ := w095606 s
  haveI := w498268 s v hc hfix
  haveI := w789853 s v hc
  have hind := w199302 s v hc T hT hG
  haveI := w402977 s v hc T hT hB hG
  have w802162 : IsTranscendenceBasis (w283887 s v hc) (w783352 v T hT) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  haveI : Algebra.EssFiniteType (w283887 s v hc) (ResidueField v.valuationSubring) := by
    haveI : Algebra.EssFiniteType (w283887 s v hc)
        (IntermediateField.adjoin (w283887 s v hc) (Set.range (w783352 v T hT))) :=
      IntermediateField.essFiniteType_iff.2 ⟨Finset.univ.image (w783352 v T hT), by simp⟩
    exact Algebra.EssFiniteType.comp (w283887 s v hc)
      (IntermediateField.adjoin (w283887 s v hc) (Set.range (w783352 v T hT))) _
  obtain ⟨S, hS, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (w283887 s v hc)
    (ResidueField v.valuationSubring)
  have hcard : Fintype.card S = g := by
    have := hS.lift_cardinalMk_eq w802162
    simpa using this
  let e : Fin g ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  choose z hz using fun i : Fin g => residue_surjective ((e i : S) : ResidueField v.valuationSubring)
  let T' : Fin g → F := fun i => (z i : F)
  have hT' : ∀ i, v (T' i) ≤ 1 := fun i => (z i).2
  have hres : w783352 v T' hT' = fun i => ((e i : S) : ResidueField v.valuationSubring) := funext hz
  have w105903 : AlgebraicIndependent (w283887 s v hc) (w783352 v T' hT') := by
    rw [hres]
    exact hS.1.comp e e.injective
  have hG' := w181085 s v hc T' hT' w105903
  have hAI : AlgebraicIndependent w687479 T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra w713276
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 w713276
    have h1 := hG' P
    rw [hP, map_zero] at h1
    have h2 := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1] at h2
    exact hd ((Valuation.zero_iff s.v).1 (nonpos_iff_eq_zero.1 h2))
  have hB' : v359387 w687479 T' := ((w768197 w687479 F g T).2.2 hB).2.1 T' hAI
  refine ⟨T', hB', hG', ?_⟩
  intro x hx
  obtain ⟨y, w964859⟩ : ∃ y, residue v.valuationSubring (⟨x, hx⟩ : v.valuationSubring) = y := ⟨_, rfl⟩
  let A : Subfield (ResidueField v.valuationSubring) := Subfield.closure (Set.range (w783352 v T' hT'))
  haveI : CharP A s.p := w332657 s v hc A
  let B : IntermediateField A (ResidueField v.valuationSubring) :=
    IntermediateField.adjoin A (Set.range (algebraMap (w283887 s v hc) (ResidueField v.valuationSubring)))
  haveI hAB : Algebra.IsSeparable A B := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, hn, hw⟩ := w971062 s v hc hfix w w.2
    refine Polynomial.Separable.of_dvd (galois_poly_separable s.p (s.p ^ n) (dvd_pow_self _ hn.ne'))
      (minpoly.dvd A _ ?_)
    rw [map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    exact hw
  have hle : ∀ a ∈ IntermediateField.adjoin (w283887 s v hc) (S : Set (ResidueField v.valuationSubring)),
      a ∈ B := by
    intro a ha
    have ha' : a ∈ (IntermediateField.adjoin (w283887 s v hc)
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
  haveI hBK : Algebra.IsSeparable B (ResidueField v.valuationSubring) := ⟨fun w =>
    w182343 ((algebraMap (IntermediateField.adjoin (w283887 s v hc)
      (S : Set (ResidueField v.valuationSubring))) (ResidueField v.valuationSubring)).codRestrict B
        fun a => hle a a.2) (fun _ => rfl) (Algebra.IsSeparable.isSeparable _ w)⟩
  haveI : Algebra.IsSeparable A (ResidueField v.valuationSubring) := Algebra.IsSeparable.trans A B _
  have hy : IsSeparable A y := Algebra.IsSeparable.isSeparable A y
  have hm0 : aeval y (minpoly A y) = 0 := minpoly.aeval A y
  have hm1 : aeval y (derivative (minpoly A y)) ≠ 0 := hy.aeval_derivative_ne_zero hm0
  choose ℓ w482188 w302672 using fun i : ℕ => w752429 v T' hT'
    ((minpoly A y).coeff i : ResidueField v.valuationSubring) ((minpoly A y).coeff i).2
  let w199858 : (v.valuationSubring)[X] := ∑ i ∈ (minpoly A y).support, monomial i (ℓ i)
  have w686118 : ∀ n, w199858.coeff n = if n ∈ (minpoly A y).support then ℓ n else 0 := by
    intro n
    simp [w199858, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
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
    · exact w482188 i
    · rw [map_zero]
      exact zero_mem _
  · rw [coeff_map]
    exact (w199858.coeff i).2
  · rw [hcoe, ← w209940.v802981, w000881, w157193, eval_map_algebraMap]
    exact hm0
  · rw [derivative_map, hcoe]
    refine w498555 v _ ?_
    rw [w000881, ← derivative_map, w157193, derivative_map, eval_map_algebraMap]
    exact hm1

end w439130.w611278.Dual

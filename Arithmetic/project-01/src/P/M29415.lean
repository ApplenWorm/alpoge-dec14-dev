import Mathlib
import P.M75639

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial E291425
noncomputable section

open Classical in
def w302740 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (a : Ω) : IsLocalRing.ResidueField W :=
  if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0

def w454585 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (w771037 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') : Prop :=
  ∀ a : w687479, a ∈ V → algebraMap w687479 Ω a ∈ W ∧ φ (w302740 W (algebraMap w687479 Ω a)) = algebraMap (w771037 V) Ω' (w657514 V a)

def w736977 (S : w911996 w687479) {Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω)
    (u : S.ι → Ω) : Prop :=
  (∀ i, u i ∈ W) ∧ ∀ P : MvPolynomial S.ι w687479, (∀ m, P.coeff m ∈ V) → (W.valuation (aeval u P) < 1 ↔ w296764 V P ∈ w945785 S V)

theorem w517991 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {a : Ω} (h : a ∈ W) :
    w302740 W a = IsLocalRing.residue W ⟨a, h⟩ := by
  simp [w302740, h]

theorem w014205 {σ Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (w771037 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') (hφ : w454585 V W φ) (u : σ → Ω)
    (hu : ∀ i, u i ∈ W) (P : MvPolynomial σ w687479) (hP : ∀ m, P.coeff m ∈ V) :
    φ (w302740 W (aeval u P)) = aeval (fun i => φ (w302740 W (u i))) (w296764 V P) := by
  classical
  have hc : ∀ m, algebraMap w687479 Ω (P.coeff m) ∈ W := fun m => (hφ _ (hP m)).1
  let x : W := ∑ m ∈ P.support,
    (⟨algebraMap w687479 Ω (P.coeff m), hc m⟩ : W) * ∏ i ∈ m.support, (⟨u i, hu i⟩ : W) ^ m i
  have hx : (x : Ω) = aeval u P := by
    rw [aeval_def, eval₂_eq]
    rw [← W.subtype_apply x, map_sum]
    simp only [W.subtype_apply, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have hres : w302740 W (aeval u P) = IsLocalRing.residue W x := by
    rw [← hx]
    exact w517991 W x.2
  rw [hres, w296764, map_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial, Finsupp.prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← w517991 W (hc m), (hφ _ (hP m)).2]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [w517991 W (hu i)]

theorem w841088 {σ : Type} (V : ValuationSubring w687479) (P : MvPolynomial σ w687479)
    (m : σ →₀ ℕ) : (w296764 V P).coeff m = w657514 V (P.coeff m) := by
  classical
  simp only [w296764, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    simp only [w657514, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem w860764 {σ : Type} (V : ValuationSubring w687479) (Q : MvPolynomial σ (w771037 V)) :
    ∃ P : MvPolynomial σ w687479, (∀ m, P.coeff m ∈ V) ∧ w296764 V P = Q := by
  obtain ⟨P₀, hP₀⟩ := map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective Q
  refine ⟨map V.subtype P₀, fun m => ?_, ?_⟩
  · rw [coeff_map]
    exact (P₀.coeff m).2
  · ext m
    rw [w841088, coeff_map, ← hP₀, coeff_map]
    simp only [w657514, ValuationSubring.subtype_apply, SetLike.coe_mem, ↓reduceDIte]

theorem w396640 (S : w911996 w687479) {Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (h : w354130 S V)
    (W : ValuationSubring Ω) {Ω' : Type} [Field Ω'] [Algebra (w771037 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω')
    (hφ : w454585 V W φ) (u : S.ι → Ω) (hu : w736977 S V W u) : (w998770 S V h).v893965 (fun i => φ (w302740 W (u i))) := by
  obtain ⟨w738766, hiff⟩ := hu
  have key : ∀ Q, aeval (fun i : S.ι => φ (w302740 W (u i))) Q = 0 ↔ Q ∈ w945785 S V := by
    intro Q
    obtain ⟨P, w161318, rfl⟩ := w860764 V Q
    have hmem : aeval u P ∈ W := by
      rw [aeval_def]
      exact eval₂_mem (fun m _ => (hφ _ (w161318 m)).1) w738766
    rw [← hiff P w161318, ← w014205 V W φ hφ u w738766 P w161318, map_eq_zero_iff φ φ.injective]
    simp only [w302740, hmem, ↓reduceDIte]
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  ext Q
  exact key Q


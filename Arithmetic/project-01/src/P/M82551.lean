module
public import P.M53833

noncomputable section
namespace w439130.w611278.w561494.w044291
open Dual Polynomial
open scoped NNReal

private lemma v045981 {K : Type*} [Field K] (w : Valuation K ℝ≥0)
    (a : w.valuationSubring) : IsUnit a ↔ w a = 1 := by
  have ha : w a ≤ 1 := a.2
  constructor
  · rintro ha'
    obtain ⟨b, hb⟩ := ha'.exists_right_inv
    have hK : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : w.valuationSubring => (x : K)) hb
      simpa using this
    have hb1 : w b ≤ 1 := b.2
    by_contra w713276
    have hlt := mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne ha w713276) hb1
    rw [← map_mul, hK, map_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    have w713276 : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    let b : w.valuationSubring := ⟨(a : K)⁻¹, by
      show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ w713276])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

private lemma w042362 {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ w a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    v045981]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, ne_of_lt⟩

private lemma w275686 {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w a = 1 := by
  rw [Ne, w042362]
  exact ⟨fun h => le_antisymm a.2 (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

private lemma w513429 {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : q.Monic) : ∃ s : Multiset A, q = (s.map fun a => X - C a).prod := by
  classical
  set p := q.map (algebraMap A K) with hp
  have pm : p.Monic := hq.map _
  have hroots : ∀ α ∈ p.roots, ∃ a : A, algebraMap A K a = α := by
    intro α hα
    have hint : IsIntegral A α :=
      ⟨q, hq, by rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots pm.ne_zero).1 hα⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 hint
  let lift : K → A := fun α => if h : ∃ a : A, algebraMap A K a = α then h.choose else 0
  obtain ⟨w975141, hs⟩ : ∃ w975141 : Multiset A, w975141.map (algebraMap A K) = p.roots := by
    refine ⟨p.roots.map lift, ?_⟩
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p.roots]
    refine Multiset.map_congr rfl fun α hα => ?_
    simp only [Function.comp_apply, lift, dif_pos (hroots α hα), id]
    exact (hroots α hα).choose_spec
  refine ⟨w975141, Polynomial.map_injective (algebraMap A K) (fun a b h => Subtype.ext h) ?_⟩
  calc q.map (algebraMap A K) = (p.roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm IsAlgClosed.card_roots_eq_natDegree).symm
    _ = _ := by
        rw [← hs, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a _ => ?_
        simp

private lemma w011377 {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : IsUnit q.leadingCoeff) (e : A) (he : IsLocalRing.residue A (q.eval e) = 0) :
    ∃ z, q.eval z = 0 ∧ IsLocalRing.residue A z = IsLocalRing.residue A e := by
  obtain ⟨u, hu⟩ := hq
  have hm : (C ((u⁻¹ : Aˣ) : A) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  obtain ⟨s, hs⟩ := w513429 A _ hm
  have key : ∀ x, (C ((u⁻¹ : Aˣ) : A) * q).eval x = (s.map fun a => x - a).prod := by
    intro x
    rw [hs, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have h0 : IsLocalRing.residue A ((s.map fun a => e - a).prod) = 0 := by
    rw [← key, eval_mul, eval_C, map_mul, he, mul_zero]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at h0
  obtain ⟨a, ha, hae⟩ := h0
  refine ⟨a, ?_, ?_⟩
  · have h := key a
    rw [eval_mul, eval_C, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)] at h
    exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
  · simp only [Function.comp_apply, map_sub] at hae
    exact (sub_eq_zero.1 hae).symm

variable {F Ω : Type} [Field F] [Field Ω] [Algebra w687479 F] [Algebra w687479 Ω] {g : ℕ} {s : w267866}
  {v : Valuation F ℝ≥0} {w : Valuation Ω ℝ≥0} {ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring}
  {T : Fin g → F} {t : Fin g → Ω}

private structure w638417 (s : w267866) (v : Valuation F ℝ≥0) (w : Valuation Ω ℝ≥0)
    (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring) (T : Fin g → F) (t : Fin g → Ω) :
    Prop where
  w024289 : ∀ c, v (algebraMap w687479 F c) = s.v c
  w807276 : ∀ c, w (algebraMap w687479 Ω c) = s.v c
  w567837 : ∀ i, v (T i) ≤ 1
  w299109 : ∀ i, w (t i) ≤ 1
  res_const : ∀ c h h', ι ⟨algebraMap w687479 F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap w687479 Ω c, h'⟩
  w296285 : ∀ i h h', ι ⟨T i, h⟩ = IsLocalRing.residue _ ⟨t i, h'⟩
  zero_iff : ∀ x, ι x = 0 ↔ v x < 1
  w290733 : w549286 s.v v T

private lemma v768555 (P : MvPolynomial (Fin g) w687479) (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, MvPolynomial.map s.v.valuationSubring.subtype P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, (Valuation.mem_valuationSubring_iff _ _).2 (hP d)⟩,
    ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

private lemma w638417.v950772 (D : w638417 s v w ι T t) (P : MvPolynomial (Fin g) w687479)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨P', rfl⟩ := v768555 P hP
  let φv : s.v.valuationSubring →+* v.valuationSubring := (algebraMap w687479 F).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.w024289]; exact hc
  let w699763 : s.v.valuationSubring →+* w.valuationSubring := (algebraMap w687479 Ω).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.w807276]; exact hc
  let w934137 : Fin g → v.valuationSubring := fun i => ⟨T i, D.w567837 i⟩
  let w731930 : Fin g → w.valuationSubring := fun i => ⟨t i, D.w299109 i⟩
  have eT : ((MvPolynomial.eval₂ φv w934137 P' : v.valuationSubring) : F) =
      MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype φv w934137 P'
  have w368920 : ((MvPolynomial.eval₂ w699763 w731930 P' : w.valuationSubring) : Ω) =
      MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype w699763 w731930 P'
  have w573381 : MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ v.valuationSubring :=
    eT ▸ (MvPolynomial.eval₂ φv w934137 P').2
  have hw : MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ w.valuationSubring :=
    w368920 ▸ (MvPolynomial.eval₂ w699763 w731930 P').2
  refine ⟨w573381, hw, ?_⟩
  have w392221 : (⟨_, w573381⟩ : v.valuationSubring) = MvPolynomial.eval₂ φv w934137 P' := Subtype.ext eT.symm
  have kw : (⟨_, hw⟩ : w.valuationSubring) = MvPolynomial.eval₂ w699763 w731930 P' := Subtype.ext w368920.symm
  rw [w392221, kw, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => D.res_const c.1 _ _
  · funext i
    exact D.w296285 i _ _

private lemma w638417.v791575 (D : w638417 s v w ι T t) (P : MvPolynomial (Fin g) w687479)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) (h1 : v (MvPolynomial.aeval T P) = 1) :
    w (MvPolynomial.aeval t P) = 1 ∧
      ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨h, h', e⟩ := D.v950772 P hP
  refine ⟨?_, h, h', e⟩
  have w713276 : ι ⟨_, h⟩ ≠ 0 := fun h0 => (ne_of_lt ((D.zero_iff _).1 h0)) h1
  rw [e] at w713276
  exact (w275686 w _).1 w713276

private lemma v563462 (hG : w549286 s.v v T) (P : MvPolynomial (Fin g) w687479) (hP : P ≠ 0) :
    ∃ c : w687479, c ≠ 0 ∧ (∀ d, s.v ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) = 1 := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d))
    (MvPolynomial.support_nonempty.2 hP)
  have hc : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have w890153 : s.v (P.coeff d₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have w734129 : ∀ d, s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d) ≤ 1 := by
    intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 w890153), mul_one]
      exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, mul_zero]
      exact zero_le_one
  refine ⟨P.coeff d₀, hc, w734129, ?_⟩
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d _ => w734129 d) ?_
  have h1 : (MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀ = 1 := by
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc]
  have hm : d₀ ∈ (MvPolynomial.C (P.coeff d₀)⁻¹ * P).support := by
    rw [MvPolynomial.mem_support_iff, h1]
    exact one_ne_zero
  calc (1 : ℝ≥0) = s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀) := by rw [h1, map_one]
    _ ≤ _ := Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d)) hm

private lemma w940624 (hG : w549286 s.v v T) (P : MvPolynomial (Fin g) w687479) (hP : v (MvPolynomial.aeval T P) ≤ 1)
    (d) : s.v (P.coeff d) ≤ 1 := by
  classical
  by_cases hd : d ∈ P.support
  · rw [hG] at hP
    exact le_trans (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd) hP
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le_one

private lemma w638417.w348245 (D : w638417 s v w ι T t) (p q : MvPolynomial (Fin g) w687479) (hq : q ≠ 0) {x : F} {z : Ω}
    (hx : x * MvPolynomial.aeval T q = MvPolynomial.aeval T p) (hxv : v x ≤ 1)
    (hz : z * MvPolynomial.aeval t q = MvPolynomial.aeval t p) :
    w z ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨z, h'⟩ := by
  obtain ⟨c, -, w094685, hv1⟩ := v563462 D.w290733 q hq
  have hx1 : x * MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hx]
    ring
  have w922698 : z * MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hz]
    ring
  have hp1 : ∀ d, s.v ((MvPolynomial.C c⁻¹ * p).coeff d) ≤ 1 :=
    w940624 D.w290733 _ (by rw [← hx1, map_mul, hv1, mul_one]; exact hxv)
  obtain ⟨hw1, hqv, hqw, eq⟩ := D.v791575 _ w094685 hv1
  obtain ⟨w710571, w683248, f670928⟩ := D.v950772 _ hp1
  have hzw : w z ≤ 1 := by
    have h := congrArg w w922698
    rw [map_mul, hw1, mul_one] at h
    rw [h]
    exact (Valuation.mem_valuationSubring_iff _ _).1 w683248
  refine ⟨hzw, fun h h' => ?_⟩
  have ev : (⟨x, h⟩ : v.valuationSubring) * ⟨_, hqv⟩ = ⟨_, w710571⟩ := Subtype.ext hx1
  have w784294 : (⟨z, h'⟩ : w.valuationSubring) * ⟨_, hqw⟩ = ⟨_, w683248⟩ := Subtype.ext w922698
  have w713276 : IsLocalRing.residue _ (⟨_, hqw⟩ : w.valuationSubring) ≠ 0 := (w275686 w _).2 hw1
  apply mul_right_cancel₀ w713276
  calc ι ⟨x, h⟩ * IsLocalRing.residue _ ⟨_, hqw⟩ = ι (⟨x, h⟩ * ⟨_, hqv⟩) := by rw [map_mul ι, eq]
    _ = IsLocalRing.residue _ (⟨z, h'⟩ * ⟨_, hqw⟩) := by rw [ev, f670928, w784294]
    _ = _ := map_mul _ _ _

end w439130.w611278.w561494.w044291

namespace w439130.w611278.w561494
open Dual Polynomial w044291
open scoped NNReal

public theorem w316081 : w038833 := by
  intro _ w120792 w784561 F _ _ s v g Ω _ _ _ w ι ⟨T, hch⟩ hw w886568 w839050
  have hT : ∀ i, v (T i) ≤ 1 := hch.frame.mem
  have hind : AlgebraicIndependent w687479 T := hch.frame.basis.1
  have hvw : v767183 s v := (w784561 F s v).1 hch.place
  choose t' ht' using fun i => IsLocalRing.residue_surjective (ι ⟨T i, hT i⟩)
  let t : Fin g → Ω := fun i => (t' i : Ω)
  have D : w638417 s v w ι T t :=
    { w024289 := hch.place.const
      w807276 := hw.1
      w567837 := hT
      w299109 := fun i => (t' i).2
      res_const := w839050
      w296285 := fun i _ _ => (ht' i).symm
      zero_iff := w886568
      w290733 := hch.w290733 }
  have w932184 : AlgebraicIndependent w687479 t := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP0
    by_contra hP
    obtain ⟨c, -, w734129, hv1⟩ := v563462 D.w290733 P hP
    have h := (D.v791575 _ w734129 hv1).1
    rw [map_mul, MvPolynomial.aeval_C, hP0, mul_zero, map_zero] at h
    exact zero_ne_one h
  have w249976 := algebraicIndependent_iff_injective_aeval.1 hind
  have w684869 := algebraicIndependent_iff_injective_aeval.1 w932184
  set K := IntermediateField.adjoin w687479 (Set.range T)
  let a₀ : K →ₐ[w687479] Ω :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin g) w687479)) w684869).comp hind.reprField
  have hK : ∀ k : K, v (k : F) ≤ 1 →
      w (a₀ k) ≤ 1 ∧ ∀ h h', ι ⟨(k : F), h⟩ = IsLocalRing.residue _ ⟨a₀ k, h'⟩ := by
    intro k hk
    obtain ⟨p, q, hq, hf⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) w687479) (hind.reprField k)
    have w190203 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have w182318 : (k : F) = MvPolynomial.aeval T p / MvPolynomial.aeval T q := by
      have hk' : k = hind.aevalEquivField (hind.reprField k) := (hind.aevalEquivField.apply_symm_apply k).symm
      rw [hk', AlgebraicIndependent.aevalEquivField_apply_coe, ← hf, map_div₀]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    have w643704 : a₀ k = MvPolynomial.aeval t p / MvPolynomial.aeval t q := by
      show IsFractionRing.liftAlgHom w684869 (hind.reprField k) = _
      rw [← hf, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    refine D.w348245 p q w190203 ?_ hk ?_
    · rw [w182318]
      exact div_mul_cancel₀ _ fun h => w190203 (w249976 (h.trans (map_zero _).symm))
    · rw [w643704]
      exact div_mul_cancel₀ _ fun h => w190203 (w684869 (h.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hch.etale
  obtain ⟨w110784, w945118, w505369, -⟩ := id hy
  have hqm : (minpoly K y).Monic := minpoly.monic w110784
  have w403622 : (minpoly K y).map (algebraMap K F) ∈ Polynomial.lifts (algebraMap v.valuationSubring F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (w505369 n)⟩, rfl⟩
  obtain ⟨w255117, w004919, -, w624230⟩ := Polynomial.lifts_and_natDegree_eq_and_monic w403622 (hqm.map _)
  have w593853 : v y ≤ 1 := by
    have hint : IsIntegral v.valuationSubring y := ⟨w255117, w624230, by
      rw [← Polynomial.eval_map, w004919, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
    obtain ⟨w989778, hyA⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hyA]
    exact w989778.2
  let w491099 : v.valuationSubring := ⟨y, w593853⟩
  have w007162 : w255117.eval w491099 = 0 := by
    apply Subtype.ext
    change algebraMap v.valuationSubring F (w255117.eval w491099) = 0
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, w004919, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval K y
  have w894817 : (minpoly K y).map (a₀ : K →+* Ω) ∈ Polynomial.lifts (algebraMap w.valuationSubring Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (w505369 n)).1⟩, rfl⟩
  obtain ⟨w681898, w290141, -, w054843⟩ := Polynomial.lifts_and_natDegree_eq_and_monic w894817 (hqm.map _)
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (ι w491099)
  have w639332 : w681898.map (IsLocalRing.residue w.valuationSubring) = w255117.map ι := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have h1 := congrArg (fun p => p.coeff n) w290141
    have h2 := congrArg (fun p => p.coeff n) w004919
    simp only [Polynomial.coeff_map] at h1 h2
    have e1 : w681898.coeff n = ⟨a₀ ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (w505369 n)).1⟩ := Subtype.ext h1
    have e2 : w255117.coeff n = ⟨algebraMap K F ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (w505369 n)⟩ := Subtype.ext h2
    rw [e1, e2]
    exact ((hK _ (w505369 n)).2 _ _).symm
  have w432456 : IsLocalRing.residue _ (w681898.eval e) = 0 := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, w639332, he, Polynomial.eval_map, Polynomial.eval₂_hom, w007162,
      map_zero]
  obtain ⟨z, w333658, hzr⟩ :=
    w011377 w.valuationSubring w681898 (by rw [w054843.leadingCoeff]; exact isUnit_one) e w432456
  have w409143 : (minpoly K y).eval₂ (a₀ : K →+* Ω) (z : Ω) = 0 := by
    rw [← Polynomial.eval_map, ← w290141, Polynomial.eval_map]
    change w681898.eval₂ (algebraMap w.valuationSubring Ω) (algebraMap w.valuationSubring Ω z) = 0
    rw [Polynomial.eval₂_hom, w333658, map_zero]
  letI : Algebra K Ω := (a₀ : K →+* Ω).toAlgebra
  let pb := IntermediateField.adjoin.powerBasis w110784
  have hgen : Polynomial.aeval (z : Ω) (minpoly K pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Polynomial.aeval_def]
    exact w409143
  let w772004 : F ≃ₐ[K] IntermediateField.adjoin K {y} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq w945118.symm)
  let w528889 : F →ₐ[K] Ω := (pb.lift _ hgen).comp w772004.toAlgHom
  have w791419 : ∀ k : K, w528889 (algebraMap K F k) = a₀ k := fun k => w528889.commutes k
  have hby : w528889 y = z := by
    have h : w772004 y = pb.gen := by
      apply Subtype.ext
      simp [w772004, pb]
    show pb.lift _ hgen (w772004 y) = z
    rw [h, PowerBasis.lift_gen]
  let a : F →ₐ[w687479] Ω :=
    { w528889.toRingHom with
      commutes' := fun c => by
        show w528889 (algebraMap w687479 F c) = algebraMap w687479 Ω c
        rw [IsScalarTower.algebraMap_apply w687479 K F c, w791419]
        exact a₀.commutes c }
  have haK : ∀ k : K, a (algebraMap K F k) = a₀ k := w791419
  have hay : a y = z := hby
  have w633072 : ∀ x ∈ Subring.closure (insert y {x ∈ Set.range (algebraMap K F) | v x ≤ 1}),
      ∃ (w139685 : v.valuationSubring) (w482496 : w.valuationSubring), (w139685 : F) = x ∧ (w482496 : Ω) = a x ∧
        ι w139685 = IsLocalRing.residue _ w482496 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hxy | ⟨⟨k, rfl⟩, hk⟩
      · rw [hxy]
        exact ⟨w491099, z, rfl, hay.symm, by rw [hzr, he]⟩
      · exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 hk⟩,
          ⟨a₀ k, (Valuation.mem_valuationSubring_iff _ _).2 (hK k hk).1⟩, rfl, (haK k).symm, (hK k hk).2 _ _⟩
    | zero => exact ⟨0, 0, by simp, by simp, by rw [map_zero, map_zero]⟩
    | one => exact ⟨1, 1, by simp, by simp, by rw [map_one, map_one]⟩
    | add x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ + v₂, w₁ + w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_add, map_add, e₁, e₂]⟩
    | neg x₁ _ h₁ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      exact ⟨-v₁, -w₁, by simp [hv₁], by simp [hw₁], by rw [map_neg, map_neg, e₁]⟩
    | mul x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ * v₂, w₁ * w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_mul, map_mul, e₁, e₂]⟩
  have hF : ∀ x, v x ≤ 1 → w (a x) ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩ := by
    intro x hx
    obtain ⟨p, hp, d, hd, w110546, hxd⟩ := w120792 K F v y hy x hx
    obtain ⟨w165243, w857491, w710571, w683248, f670928⟩ := w633072 p hp
    obtain ⟨w269440, w080424, w672845, w959680, w644468⟩ := w633072 d hd
    have w713276 : ι w269440 ≠ 0 := fun h0 => (ne_of_lt ((w886568 _).1 h0)) (by rw [w672845]; exact w110546)
    rw [w644468] at w713276
    have w721472 : w (w080424 : Ω) = 1 := (w275686 w _).1 w713276
    have hax : a x * (w080424 : Ω) = w857491 := by rw [w959680, w683248, ← map_mul, hxd]
    have hwx : w (a x) ≤ 1 := by
      have h := congrArg w hax
      rw [map_mul, w721472, mul_one] at h
      rw [h]
      exact w857491.2
    refine ⟨hwx, fun h h' => ?_⟩
    have ev : (⟨x, h⟩ : v.valuationSubring) * w269440 = w165243 := Subtype.ext (by simp [w672845, w710571, hxd])
    have w784294 : (⟨a x, h'⟩ : w.valuationSubring) * w080424 = w857491 := Subtype.ext (by simp [hax])
    apply mul_right_cancel₀ w713276
    calc ι ⟨x, h⟩ * IsLocalRing.residue _ w080424 = ι (⟨x, h⟩ * w269440) := by rw [map_mul ι, w644468]
      _ = IsLocalRing.residue _ (⟨a x, h'⟩ * w080424) := by rw [ev, f670928, w784294]
      _ = _ := map_mul _ _ _
  refine ⟨a, ?_, fun x h h' => (hF x h).2 h h'⟩
  refine Valuation.ext fun x => ?_
  change w (a x) = v x
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero, map_zero]
  obtain ⟨c, hc⟩ := hvw.2 x
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx0
  have hc0 : c ≠ 0 := fun h => hvx (by rw [hc, h, map_zero])
  have hcF : algebraMap w687479 F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have w890153 : s.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hu1 : v (x / algebraMap w687479 F c) = 1 := by rw [map_div₀, hc, D.w024289, div_self w890153]
  obtain ⟨hwu, hres⟩ := hF _ (le_of_eq hu1)
  have w713276 : ι ⟨x / algebraMap w687479 F c, (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq hu1)⟩ ≠ 0 := fun h0 => (ne_of_lt ((w886568 _).1 h0)) hu1
  rw [hres _ hwu] at w713276
  have w906648 : w (a (x / algebraMap w687479 F c)) = 1 := (w275686 w _).1 w713276
  calc w (a x) = w (a (x / algebraMap w687479 F c * algebraMap w687479 F c)) := by rw [div_mul_cancel₀ x hcF]
    _ = v x := by rw [map_mul, map_mul, w906648, a.commutes, D.w807276, one_mul,    ← hc]

end w439130.w611278.w561494

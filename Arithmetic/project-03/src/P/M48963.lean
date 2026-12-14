module
public import P.M36717

noncomputable section
namespace w439130.w611278.Dual.w703637
open Polynomial
open scoped NNReal

namespace w351438

variable {F : Type} [Field F] {v : Valuation F ℝ≥0}

private lemma w688505 {x : F} (hx : v x ≤ 1) : w915798 v x hx = 0 ↔ v x < 1 := by
  unfold w915798
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private lemma w539692 {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x * y) ≤ 1) :
    w915798 v (x * y) hxy = w915798 v x hx * w915798 v y hy :=
  map_mul (IsLocalRing.residue v.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private lemma w374352 {x y : F} (e : x = y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    w915798 v x hx = w915798 v y hy := by
  subst e; rfl

private def v392561 (v : Valuation F ℝ≥0) (K : Subfield (w507421 v)) : Subring F :=
  (K.toSubring.comap (IsLocalRing.residue v.valuationSubring)).map v.valuationSubring.subtype

private lemma w609595 {K : Subfield (w507421 v)} {x : F} (hx : v x ≤ 1) :
    x ∈ v392561 v K ↔ w915798 v x hx ∈ K := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

variable [Algebra w687479 F]

private lemma w509576 (w095606 : w061316) {s : w267866} (w618899 : w399005 s v) (K : Subfield (w507421 v))
    (hK : ∀ y : w507421 v, y ^ s.p ∈ K) (c : w687479) (hc : s.v c ≤ 1) : algebraMap w687479 F c ∈ v392561 v K := by
  have hc' : v (algebraMap w687479 F c) ≤ 1 := by rw [w618899.const]; exact hc
  rw [w609595 hc']
  obtain ⟨n, hn, hlt⟩ := (w095606 s).2.1 c hc
  have h0 : IsLocalRing.residue v.valuationSubring
      ((⟨algebraMap w687479 F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap w687479 F c, hc'⟩) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    have e1 : (((⟨algebraMap w687479 F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap w687479 F c, hc'⟩ :
        v.valuationSubring) : F) = algebraMap w687479 F (c ^ s.p ^ n - c) := by
      rw [map_sub, map_pow]; rfl
    rw [e1, w618899.const]
    exact hlt
  rw [map_sub, map_pow, sub_eq_zero] at h0
  have e : w915798 v (algebraMap w687479 F c) hc' = w915798 v (algebraMap w687479 F c) hc' ^ s.p ^ n := h0.symm
  rw [e]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, pow_mul]
  exact hK _

private lemma w713358 (w095606 : w061316) {s : w267866} (w618899 : w399005 s v) {K : Subfield (w507421 v)}
    (hK : ∀ y : w507421 v, y ^ s.p ∈ K) {g : ℕ} (T : Fin g → F) (hT : ∀ i, T i ∈ v392561 v K)
    (P : MvPolynomial (Fin g) w687479) (hP : ∀ d, s.v (P.coeff d) ≤ 1) : MvPolynomial.aeval T P ∈ v392561 v K := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  exact mul_mem (w509576 w095606 w618899 K hK _ (hP d)) (Subring.prod_mem _ fun i _ => pow_mem (hT i) _)

private lemma w913582 (s : w267866) {g : ℕ} {T : Fin g → F} {y : F} (hy : y ∈ Subring.closure (Set.range T)) :
    ∃ P : MvPolynomial (Fin g) w687479, (∀ d, s.v (P.coeff d) ≤ 1) ∧ MvPolynomial.aeval T P = y := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨MvPolynomial.X i, fun d => ?_, MvPolynomial.aeval_X _ _⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  | zero => exact ⟨0, fun d => by simp, map_zero _⟩
  | one => exact ⟨1, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact s.v.map_add_le (hP d) (hQ d), map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨-P, fun d => by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact hP d, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, map_mul _ _ _⟩
    rw [MvPolynomial.coeff_mul]
    exact s.v.map_sum_le fun p _ => by rw [map_mul]; exact mul_le_one' (hP _) (hQ _)

private lemma w825403 (w095606 : w061316) {s : w267866} (w618899 : w399005 s v) {K : Subfield (w507421 v)}
    (hK : ∀ y : w507421 v, y ^ s.p ∈ K) {g : ℕ} {T : Fin g → F} (hT : ∀ i, T i ∈ v392561 v K)
    (hG : w549286 s.v v T) {y : F} (hy : y ∈ Subfield.closure (Set.range T)) (w573381 : v y ≤ 1) :
    y ∈ v392561 v K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  obtain ⟨P, -, rfl⟩ := w913582 s ha
  obtain ⟨Q, -, rfl⟩ := w913582 s hb
  by_cases h0 : MvPolynomial.aeval T Q = 0
  · rw [h0, div_zero]
    exact zero_mem _
  have w307765 : Q ≠ 0 := fun h => h0 (by rw [h, map_zero])
  obtain ⟨d₀, hd₀, hmax⟩ := Q.support.exists_max_image (fun d => s.v (Q.coeff d))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 w307765))
  have hc : Q.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hle : ∀ d, s.v (Q.coeff d) ≤ s.v (Q.coeff d₀) := fun d => by
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have w107972 : ∀ R : MvPolynomial (Fin g) w687479, MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * R) =
      algebraMap w687479 F (Q.coeff d₀)⁻¹ * MvPolynomial.aeval T R := fun R => by
    rw [map_mul, MvPolynomial.aeval_C]
  have hQ' : ∀ d, s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d) ≤ 1 := fun d => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_eq_div]
    exact div_le_one_of_le₀ (hle d) (zero_le)
  have w715335 : v (MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q)) = 1 := by
    rw [hG]
    apply le_antisymm (Finset.sup_le fun d _ => hQ' d)
    have w976843 : d₀ ∈ (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero hc) hc
    refine le_trans (le_of_eq ?_)
      (Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d)) w976843)
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  have hy' : MvPolynomial.aeval T P / MvPolynomial.aeval T Q =
      MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * P) /
        MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q) := by
    rw [w107972, w107972, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (inv_ne_zero hc))]
  rw [hy'] at w573381 ⊢
  set P' := MvPolynomial.C (Q.coeff d₀)⁻¹ * P
  set Q' := MvPolynomial.C (Q.coeff d₀)⁻¹ * Q
  have w838858 : MvPolynomial.aeval T Q' ≠ 0 := fun h => by
    rw [h, map_zero] at w715335
    exact zero_ne_one w715335
  have w403388 : v (MvPolynomial.aeval T P') ≤ 1 := by
    rw [← div_mul_cancel₀ (MvPolynomial.aeval T P') w838858, map_mul, w715335, mul_one]
    exact w573381
  have hP' : ∀ d, s.v (P'.coeff d) ≤ 1 := fun d => by
    by_cases hd : d ∈ P'.support
    · rw [hG] at w403388
      exact le_trans (Finset.le_sup (f := fun d => s.v (P'.coeff d)) hd) w403388
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have w974970 := w713358 w095606 w618899 hK T hT P' hP'
  have w045403 := w713358 w095606 w618899 hK T hT Q' hQ'
  have w146387 : v (MvPolynomial.aeval T Q') ≤ 1 := w715335.le
  rw [w609595 w403388] at w974970
  rw [w609595 w146387] at w045403
  rw [w609595 w573381]
  have hr : w915798 v (MvPolynomial.aeval T Q') w146387 ≠ 0 := by
    rw [Ne, w688505, w715335]
    exact lt_irrefl 1
  have hm := w539692 w573381 w146387 (by rw [div_mul_cancel₀ _ w838858]; exact w403388)
  rw [w374352 (div_mul_cancel₀ _ w838858) _ w403388] at hm
  rw [eq_div_of_mul_eq hr hm.symm]
  exact div_mem w974970 w045403

end w351438

open w351438 in
public theorem w041172 : w351438 := by
  intro w095606 F _ _ s v g T h
  classical
  set K := Subfield.closure (Set.range (fun y : w507421 v => y ^ s.p) ∪
    Set.range fun i => w915798 v (T i) (h.frame.mem i)) with w423438
  have hK : ∀ y : w507421 v, y ^ s.p ∈ K := fun y => Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
  have hT : ∀ i, T i ∈ v392561 v K := fun i =>
    (w609595 (h.frame.mem i)).2 (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (w507421 v) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    have h1 : v ((s.p : ℕ) : F) < 1 := by
      rw [← map_natCast (algebraMap w687479 F), h.place.const]
      exact s.lt
    have h2 : ((s.p : ℕ) : w507421 v) = w915798 v ((s.p : ℕ) : F) h1.le := by
      rw [← map_natCast (IsLocalRing.residue v.valuationSubring)]
      rfl
    rw [h2, w688505]
    exact h1
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  have hx' : v x ≤ 1 := hx
  change w915798 v x hx' ∈ K
  obtain ⟨q, hq, w255491, w345684⟩ := h.w346957 x hx'
  obtain ⟨w199858, w966650⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, (hq n).2⟩, rfl⟩ :
      q ∈ Polynomial.lifts v.valuationSubring.subtype)
  have w639332 : ∀ n, IsLocalRing.residue v.valuationSubring (w199858.coeff n) ∈ K := fun n => by
    have e0 := congrArg (fun p => Polynomial.coeff p n) w966650
    simp only [Polynomial.coeff_map] at e0
    have e : w199858.coeff n = ⟨q.coeff n, (hq n).2⟩ := Subtype.ext e0
    have w902116 := w825403 w095606 h.place hK hT h.w290733 (hq n).1 (hq n).2
    rw [w609595 (hq n).2] at w902116
    rw [e]
    exact w902116
  obtain ⟨w489474, w469301⟩ := (Polynomial.mem_lifts _).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, w639332 n⟩, by rw [Polynomial.coeff_map]; rfl⟩ :
      w199858.map (IsLocalRing.residue v.valuationSubring) ∈ Polynomial.lifts (algebraMap K (w507421 v)))
  have w000881 : ∀ r : (v.valuationSubring)[X],
      ((r.eval (⟨x, hx'⟩ : v.valuationSubring) : v.valuationSubring) : F) =
        (r.map v.valuationSubring.subtype).eval x := fun r => by
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom v.valuationSubring.subtype (⟨x, hx'⟩ : v.valuationSubring)).symm
  set w698452 := w915798 v x hx' with hxb
  have w265050 : Polynomial.aeval w698452 w489474 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, w469301, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) w199858 = 0
    rw [Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, w000881, w966650]
    exact w255491
  have w197245 : Polynomial.aeval w698452 (Polynomial.derivative w489474) ≠ 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, w469301,
      Polynomial.derivative_map, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) (Polynomial.derivative w199858) ≠ 0
    rw [Polynomial.eval₂_hom, Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, w000881,
      ← Polynomial.derivative_map, w966650, w345684]
    exact lt_irrefl 1
  have hint : IsIntegral K w698452 := ⟨Polynomial.X ^ s.p - Polynomial.C ⟨w698452 ^ s.p, hK w698452⟩,
    Polynomial.monic_X_pow_sub_C _ s.prime.ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      rfl⟩
  have hsep : IsSeparable K w698452 := by
    unfold IsSeparable
    rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    obtain ⟨r, hr⟩ := minpoly.dvd K w698452 w265050
    apply w197245
    rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  have hpc : w698452 ∈ perfectClosure K (w507421 v) :=
    (mem_perfectClosure_iff_pow_mem s.p).2 ⟨1, by rw [pow_one]; exact ⟨⟨w698452 ^ s.p, hK w698452⟩, rfl⟩⟩
  have hmem : w698452 ∈ separableClosure K (w507421 v) ⊓ perfectClosure K (w507421 v) :=
    ⟨mem_separableClosure_iff.2 hsep, hpc⟩
  rw [separableClosure_inf_perfectClosure] at hmem
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hmem
  rw [← hk]
  exact k.2

end w439130.w611278.Dual.w703637

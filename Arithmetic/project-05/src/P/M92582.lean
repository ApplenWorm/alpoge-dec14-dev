module
public import P.M66245
public import P.M20996
public import P.M95559

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial Matrix w439130.V.v878938.w657308.Derivation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

private def w842235 (i : ι) : MvPolynomial ι ℚ := map (algebraMap ℤ ℚ) (ρ i)

private def w025942 : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => w842235 ρ i.1)

private def w949416 : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i j => pderiv j.1 (w842235 ρ i)

private def w940002 (t : ι) : {i // i ∉ T} → MvPolynomial ι ℚ :=
  -((w949416 T ρ).adjugate *ᵥ fun i => pderiv t (w842235 ρ i.1))

private def w009119 (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (w949416 T ρ).det • pderiv t + ∑ j, w940002 T ρ t j • pderiv j.1

private theorem w924434 (t : ι) (r : MvPolynomial ι ℚ) :
    w009119 T ρ t r = (w949416 T ρ).det * pderiv t r +
      ∑ j, w940002 T ρ t j * pderiv j.1 r := by
  rw [w009119, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  congr 1
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

private theorem w149370 (t : ι) (i : {i // i ∉ T}) :
    w009119 T ρ t (w842235 ρ i.1) = 0 := by
  set J := w949416 T ρ
  set a : {i // i ∉ T} → MvPolynomial ι ℚ := fun i => pderiv t (w842235 ρ i.1)
  have w513829 : (J *ᵥ (J.adjugate *ᵥ a)) i = J.det * a i := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j, w940002 T ρ t j * pderiv j.1 (w842235 ρ i.1) =
      -(J *ᵥ (J.adjugate *ᵥ a)) i := by
    simp only [w940002, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_inj, mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [w924434, hsum, w513829]
  ring

private theorem w090167 (t : ι) {s : ι} (hs : s ∈ T) :
    w009119 T ρ t (X s) = if s = t then (w949416 T ρ).det else 0 := by
  rw [w924434]
  have : ∀ j : {i // i ∉ T}, pderiv j.1 (X s : MvPolynomial ι ℚ) = 0 := fun j => by
    rw [pderiv_X, Pi.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd (h ▸ hs) j.2
  simp only [this, mul_zero, Finset.sum_const_zero, add_zero, pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all

private theorem w363241 (t : ι) :
    ∀ a ∈ w025942 T ρ, w009119 T ρ t a ∈ w025942 T ρ := by
  intro a ha
  rw [w025942] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [w149370]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

private theorem w137339 {F : Type} [Field F] [CharZero F] {x : ι → F}
    (hx : w991101 T ρ x) :
    aeval x (w949416 T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' : v' = 0 := by
    refine hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => ?_
    have h := congrFun w573381 ⟨i, hi⟩
    simp only [mulVec, dotProduct, AlgHom.mapMatrix_apply, map_apply, w949416, of_apply,
      w842235, pderiv_map, aeval_map_algebraMap, Pi.zero_apply] at h
    have h1 : ∀ l : {l // l ∈ T}, v' l = 0 := fun l => by simp [v', l.2]
    have h2 : ∀ l : {l // l ∉ T}, v' l = v l := fun l => by simp [v', l.2]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)
      fun l => v' l * aeval x (pderiv l (ρ i)), ← h]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact w961853 (funext fun j => by simpa [v', j.2] using congrFun hv' j.1)

omit [DecidableEq ι] in
private theorem w041311 {F K : Type} [Field F] [CharZero F] [Field K]
    [CharZero K] {x : ι → F} (hx : w991101 T ρ x) {q : Ideal (MvPolynomial ι ℚ)}
    (hq : q ∈ (w025942 T ρ).minimalPrimes)
    (w681560 : q ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)) (f : MvPolynomial ι ℚ →+* K)
    (w029106 : ∀ r, f r = 0 ↔ r ∈ q) (w762077 : w397534 f) :
    gen (fun l => f (X l)) = ⊤ ∧ w440010 (fun l => f (X l)) x ∧
      (∀ i ∉ T, aeval (fun l => f (X l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : T => f (X t.1) := by
  classical
  set w : ι → K := fun l => f (X l)
  have hw : ∀ r, aeval w r = f r := fun r => (w222028 f r).symm
  have w395399 : ∀ g : MvPolynomial ι ℤ, aeval w g = f (map (algebraMap ℤ ℚ) g) := fun g => by
    rw [← hw, aeval_map_algebraMap]
  have w557112 : f (w949416 T ρ).det ≠ 0 := fun h =>
    w137339 T ρ hx (RingHom.mem_ker.1 (w681560 ((w029106 _).1 h)))
  have w441061 : ∀ t r, f r = 0 → f (w009119 T ρ t r) = 0 := fun t r hr =>
    (w029106 _).2 (w943292 _ (w363241 T ρ t) hq
      ((w029106 r).1 hr))
  let E : T → Derivation ℚ K K := fun t =>
    (f (w949416 T ρ).det)⁻¹ • w215283 (w009119 T ρ t) w762077 (w441061 t)
  have hE : ∀ s t : T, E t (w s) = if s = t then 1 else 0 := fun s t => by
    simp only [E, w, Derivation.smul_apply, w592450, w090167 T ρ t s.2,
      smul_eq_mul, Subtype.ext_iff]
    split_ifs
    · exact inv_mul_cancel₀ w557112
    · simp
  refine ⟨eq_top_iff.2 fun y _ => ?_, fun g hg => ?_, fun i hi => ?_, ?_⟩
  · have hmem : ∀ r, f r ∈ gen w := fun r => by
      refine IntermediateField.algebra_adjoin_le_adjoin ℚ _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨r, hw r⟩
    obtain ⟨a, b, -, rfl⟩ := w762077 y
    exact div_mem (hmem a) (hmem b)
  · rw [w395399, w029106] at hg
    have := RingHom.mem_ker.1 (w681560 hg)
    rwa [aeval_map_algebraMap] at this
  · rw [w395399]
    exact (w029106 _).2 (hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩))
  · have h := w439130.V.w874488.w309186 (fun j => w (T.equivFin.symm j))
      (fun j => E (T.equivFin.symm j)) fun i j => by
        simp [hE]
    convert h.comp _ T.equivFin.injective using 1
    ext t
    simp [w]

theorem w013826 : w728494 := by
  intro ι F _ _ _ T ρ x hx
  classical
  have : (RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  have hIP : w025942 T ρ ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F) :=
    Ideal.span_le.2 fun _ ⟨i, hi⟩ => by
    rw [← hi]
    change aeval x (w842235 ρ i.1) = 0
    rw [w842235, aeval_map_algebraMap]
    exact hx.1 i.1 i.2
  obtain ⟨q, hq, w681560⟩ := Ideal.exists_minimalPrimes_le hIP
  have : q.IsPrime := hq.1.1
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let f : MvPolynomial ι ℚ →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk q)
  have : CharZero K := charZero_of_injective_ringHom (f.comp (algebraMap ℚ _)).injective
  have w029106 : ∀ r, f r = 0 ↔ r ∈ q := fun r => by
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have w762077 : w397534 f := fun y => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι ℚ ⧸ q) y
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, hb', rfl⟩
  exact ⟨K, inferInstance, inferInstance, _, w041311 T ρ hx hq w681560 f w029106 w762077⟩

end w439130.V.w618655.Field

module
public import P.M17540

@[expose] public section

namespace w439130.V.w052580

open Polynomial

private noncomputable def w226580 : (RatFunc ℚ)[X] := X ^ 2 - C (RatFunc.X ^ 5 + 1)

private lemma w235411 : w226580.natDegree = 2 := by
  unfold w226580; compute_degree!

private lemma w536518 : w226580.Monic := by
  unfold w226580; monicity!

private lemma w899494 (r : RatFunc ℚ) : r ^ 2 ≠ RatFunc.X ^ 5 + 1 := by
  intro h
  have h5 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 5 + 1) := by
    simp [RatFunc.algebraMap_X]
  have hd : (RatFunc.X ^ 5 + 1 : RatFunc ℚ).intDegree = 5 := by
    rw [h5, RatFunc.intDegree_polynomial]
    norm_num [natDegree_X_pow_add_C]
  have w713276 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) ≠ 0 := by
    intro h0; rw [h0] at hd; simp at hd
  have hr : r ≠ 0 := by rintro rfl; exact w713276 (by simpa using h.symm)
  rw [← h, pow_two, RatFunc.intDegree_mul hr hr] at hd
  omega

private lemma w068917 : Irreducible w226580 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [w235411])
    (by rw [w235411]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [mem_roots w536518.ne_zero, IsRoot, w226580] at hr
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
  exact w899494 r (sub_eq_zero.mp hr)

private theorem w973451 : Fact (Irreducible w226580) :=
  ⟨w068917⟩

attribute [local instance] w973451

private abbrev w498825 : Type := AdjoinRoot w226580

private theorem w230920 : CharZero w498825 :=
  charZero_of_injective_algebraMap (algebraMap ℚ w498825).injective

attribute [local instance] w230920

private noncomputable def w374815 : w498825 := algebraMap (RatFunc ℚ) w498825 RatFunc.X

private noncomputable def w437723 : w498825 := AdjoinRoot.root w226580

private lemma w697611 : w437723 ^ 2 = w374815 ^ 5 + 1 := by
  have h : AdjoinRoot.mk w226580 (X ^ 2 - C (RatFunc.X ^ 5 + 1)) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_add, map_one] at h
  rw [w437723, w374815, AdjoinRoot.algebraMap_eq]
  linear_combination h

private theorem w673530 : Algebra.IsAlgebraic ℚ[X] (RatFunc ℚ) :=
  IsLocalization.isAlgebraic (RatFunc ℚ) (nonZeroDivisors ℚ[X])

attribute [local instance] w673530

private theorem w919180 : Module.Finite (RatFunc ℚ) w498825 :=
  (AdjoinRoot.powerBasis w068917.ne_zero).finite

attribute [local instance] w919180

private theorem w046925 : Algebra.IsAlgebraic ℚ[X] w498825 :=
  Algebra.IsAlgebraic.trans ℚ[X] (RatFunc ℚ) w498825

attribute [local instance] w046925

private theorem w737849 : FaithfulSMul ℚ[X] w498825 := by
  rw [faithfulSMul_iff_algebraMap_injective,
    IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) w498825]
  exact (algebraMap (RatFunc ℚ) w498825).injective.comp
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

attribute [local instance] w737849

private lemma w979294 : w374815 = algebraMap ℚ[X] w498825 X := by
  rw [w374815, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) w498825, RatFunc.algebraMap_X]

private lemma w262249 : IsTranscendenceBasis ℚ fun _ : Fin 1 => w374815 := by
  have h := (IsTranscendenceBasis.polynomial (Fin 1) ℚ).algebraMap_comp (A := w498825)
  convert h using 1
  funext i
  simp [w979294]

private lemma w673873 : Transcendental ℚ w374815 :=
  (algebraicIndependent_unique_type_iff.mp w262249.1 :)

private theorem w488126 : Algebra.FormallyEtale ℚ[X] w498825 :=
  have : Algebra.FormallyEtale ℚ[X] (RatFunc ℚ) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℚ[X])
  have : Algebra.FormallyEtale (RatFunc ℚ) w498825 :=
    Algebra.FormallyEtale.of_isSeparable _ _
  Algebra.FormallyEtale.comp ℚ[X] (RatFunc ℚ) w498825

attribute [local instance] w488126

private noncomputable def w093574 : Ω[w498825⁄ℚ] →ₗ[w498825] w498825 :=
  LinearMap.liftBaseChange w498825
      ((Algebra.linearMap ℚ[X] w498825) ∘ₗ
        (Polynomial.derivative' (R := ℚ)).liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ ℚ[X] w498825).symm.toLinearMap

private lemma w978572 : w093574 (KaehlerDifferential.D ℚ w498825 w374815) = 1 := by
  rw [w093574, LinearMap.comp_apply, LinearEquiv.coe_coe, w979294,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  simp


private noncomputable abbrev w635076 (z : w498825) : Ω[w498825⁄ℚ] :=
  KaehlerDifferential.D ℚ w498825 z

private noncomputable def w193970 (z : w498825) : w187923 ℚ w498825 1 1 :=
  PiTensorProduct.tprod w498825 fun _ => w172914 ℚ 1 fun _ => z

private lemma w940137 {M N : Type} [AddCommGroup M] [Module w498825 M]
    [AddCommGroup N] [Module w498825 N] (f : MultilinearMap w498825 (fun _ : Fin 1 => M) N)
    (a : w498825) (v : M) : f (fun _ => a • v) = a • f fun _ => v := by
  simpa using f.map_smul_univ (fun _ => a) fun _ => v

private lemma w933888 {a b z₁ z₂ : w498825} (h : a • w635076 z₁ = b • w635076 z₂) :
    a • w193970 z₁ = b • w193970 z₂ := by
  have key : ∀ (c : w498825) (z : w498825), c • w193970 z =
      PiTensorProduct.tprod w498825 fun _ : Fin 1 =>
        exteriorPower.ιMulti w498825 1 fun _ : Fin 1 => c • w635076 z := by
    intro c z
    have e1 := w940137
      (exteriorPower.ιMulti w498825 1 (M := Ω[w498825⁄ℚ])).toMultilinearMap c (w635076 z)
    rw [AlternatingMap.coe_multilinearMap] at e1
    rw [e1, w940137 (PiTensorProduct.tprod w498825)]
    rfl
  rw [key, key, h]

private noncomputable def w660317 : w187923 ℚ w498825 1 1 →ₗ[w498825] w498825 :=
  w093574 ∘ₗ exteriorPower.alternatingMapLinearEquiv
      (AlternatingMap.ofSubsingleton w498825 Ω[w498825⁄ℚ] Ω[w498825⁄ℚ] (0 : Fin 1)
        LinearMap.id) ∘ₗ
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap

private lemma w864555 (z : w498825) : w660317 (w193970 z) = w093574 (w635076 z) := by
  simp [w660317, w193970, w172914, PiTensorProduct.subsingletonEquiv_apply_tprod,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private lemma w218916 {p : ℚ[X]} (hp : p ≠ 0) : aeval w374815 p ≠ 0 :=
  fun h => w673873 ⟨p, hp, h⟩

private lemma w606215 : w374815 ≠ 0 := by
  simpa using w218916 (X_ne_zero (R := ℚ))

private lemma w221029 : w437723 ≠ 0 := by
  intro h
  have h' := w697611
  rw [h] at h'
  exact w218916 (X_pow_add_C_ne_zero (by norm_num : 0 < 5) (1 : ℚ))
    (by simp; linear_combination -h')

private lemma w547978 : w437723 ^ 2 - 5 ≠ 0 := by
  intro h
  exact w218916 (X_pow_sub_C_ne_zero (by norm_num : 0 < 5) (4 : ℚ))
    (by simp; linear_combination h - w697611)

private lemma w927224 : (2 * w437723) • w635076 w437723 = (5 * w374815 ^ 4) • w635076 w374815 := by
  have h := congrArg (KaehlerDifferential.D ℚ w498825) w697611
  simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, add_zero] at h
  simpa [mul_smul, ← Nat.cast_smul_eq_nsmul w498825] using h

private lemma w485567 : w635076 w437723 = (5 * w374815 ^ 4 / (2 * w437723)) • w635076 w374815 := by
  have h2 : (2 * w437723) ≠ 0 := mul_ne_zero two_ne_zero w221029
  calc w635076 w437723 = (2 * w437723)⁻¹ • ((2 * w437723) • w635076 w437723) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = _ := by rw [w927224, smul_smul, div_eq_mul_inv,                             mul_comm]

private noncomputable def w975244 : w498825 := w374815 ^ 2 * w437723⁻¹

private lemma w139303 : w635076 w975244 = (w374815 * (4 - w374815 ^ 5) / (2 * w437723 ^ 3)) • w635076 w374815 := by
  have w722735 : w975244 * w437723 = w374815 ^ 2 := by rw [w975244, mul_assoc, inv_mul_cancel₀ w221029, mul_one]
  have h := congrArg (KaehlerDifferential.D ℚ w498825) w722735
  rw [Derivation.leibniz, Derivation.leibniz_pow] at h
  calc w635076 w975244 = w437723⁻¹ • (w437723 • w635076 w975244) := by rw [smul_smul, inv_mul_cancel₀ w221029, one_smul]
    _ = w437723⁻¹ • ((2 * w374815) • w635076 w374815 - w975244 • w635076 w437723) := by
        congr 1
        rw [eq_sub_iff_add_eq, add_comm, h]
        norm_num [mul_smul, ← Nat.cast_smul_eq_nsmul                    w498825]
    _ = _ := by
        rw [w485567, smul_smul, ← sub_smul, smul_smul]
        congr 1
        rw [w975244]
        field_simp [w221029]
        linear_combination (4 * w374815) * w697611

private noncomputable def w226129 : Fin 2 → w187923 ℚ w498825 1 1 :=
  ![w437723⁻¹ • w193970 w374815, (w374815 * w437723⁻¹) • w193970 w374815]

private lemma w562800 {S : Set w498825} {ω : w187923 ℚ w498825 1 1}
    (c z : w498825) (hc : c ∈ S) (hz : z ∈ S) (h : ω = c • w193970 z) :
    w818004 ℚ 1 1 S ω :=
  ⟨1, fun _ => c, fun _ _ _ => z, fun _ => hc, fun _ _ _ => hz, by rw [h, Fin.sum_univ_one]; rfl⟩

private lemma w839328 (S : Subalgebra ℚ w498825) (hx : w374815 ∈ S) (w573381 : w437723⁻¹ ∈ S)
    (i : Fin 2) : w818004 ℚ 1 1 (S : Set w498825) (w226129 i) := by
  fin_cases i
  · exact w562800 _ _ w573381 hx rfl
  · exact w562800 _ _ (S.mul_mem hx w573381) hx rfl

private lemma w831338 (S : Subalgebra ℚ w498825) (hy : w437723 ∈ S) (hu : w374815⁻¹ ∈ S)
    (i : Fin 2) : w818004 ℚ 1 1 (S : Set w498825) (w226129 i) := by
  fin_cases i
  · refine w562800 ((2 / 5 : ℚ) • w374815⁻¹ ^ 4) w437723 (S.smul_mem (pow_mem hu 4) _) hy ?_
    apply w933888
    rw [w485567, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [w606215, w221029]
  · refine w562800 ((2 / 5 : ℚ) • w374815⁻¹ ^ 3) w437723 (S.smul_mem (pow_mem hu 3) _) hy ?_
    apply w933888
    rw [w485567, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [w606215, w221029]

private lemma w632718 : (1 + -w437723⁻¹ * w437723⁻¹ : w498825) = (w437723 ^ 2 - 1) / w437723 ^ 2 := by
  field_simp [w221029]
  ring

private lemma w067383 :
    (1 + ((-5 : ℚ) • w437723⁻¹) * w437723⁻¹ : w498825) = (w437723 ^ 2 - 5) / w437723 ^ 2 := by
  rw [Algebra.smul_def]
  simp only [map_neg, map_ofNat]
  field_simp [w221029]
  ring

private lemma w457739 : w437723 ^ 2 - 1 ≠ 0 := by
  rw [w697611, add_sub_cancel_right]
  exact pow_ne_zero _ w606215

private lemma w078779 (S : Subalgebra ℚ w498825) (ht : w975244 ∈ S)
    (ha : (1 + -w437723⁻¹ * w437723⁻¹)⁻¹ ∈ S) (hb : (1 + ((-5 : ℚ) • w437723⁻¹) * w437723⁻¹)⁻¹ ∈ S)
    (i : Fin 2) : w818004 ℚ 1 1 (S : Set w498825) (w226129 i) := by
  fin_cases i
  · refine w562800
      ((-2 : ℚ) • (w975244 ^ 2 * (1 + -w437723⁻¹ * w437723⁻¹)⁻¹ * (1 + ((-5 : ℚ) • w437723⁻¹) * w437723⁻¹)⁻¹)) w975244
      (S.smul_mem (S.mul_mem (S.mul_mem (pow_mem ht 2) ha) hb) _) ht ?_
    apply w933888
    rw [w139303, smul_smul]
    congr 1
    rw [w632718, w067383, inv_div, inv_div, Algebra.smul_def, w975244]
    simp only [map_neg, map_ofNat]
    field_simp [w606215, w221029, w457739, w547978]
    linear_combination (w437723 ^ 2 + w374815 ^ 5 - 5) * w697611
  · refine w562800 ((-2 : ℚ) • (1 + ((-5 : ℚ) • w437723⁻¹) * w437723⁻¹)⁻¹) w975244
      (S.smul_mem hb _) ht ?_
    apply w933888
    rw [w139303, smul_smul]
    congr 1
    rw [w067383, inv_div, Algebra.smul_def]
    simp only [map_neg, map_ofNat]
    field_simp [w606215, w221029, w547978]
    linear_combination w697611

private lemma w428990 (S : Subalgebra ℚ w498825)
    (hloc : ∀ a ∈ S, a⁻¹ ∈ S ∨ ∀ c ∈ S, (1 + c * a)⁻¹ ∈ S) (hx : w374815 ∈ S) (hy : w437723 ∈ S)
    (i : Fin 2) : w818004 ℚ 1 1 (S : Set w498825) (w226129 i) := by
  rcases hloc w437723 hy with h | h
  · exact w839328 S hx h i
  · refine w831338 S hy ?_ i
    have e : w374815⁻¹ = -w374815 ^ 4 * (1 + -w437723 * w437723)⁻¹ := by
      rw [show (1 + -w437723 * w437723) = -w374815 ^ 5 by linear_combination -w697611]
      field_simp [w606215]
    rw [e]
    exact S.mul_mem (S.neg_mem (pow_mem hx 4)) (h _ (S.neg_mem hy))

section LocalRing

variable {K : Type} [Field K] [Algebra ℚ K] (Y : v827334 ℚ K)

private def w362052 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.w667821 b)) :
    Subalgebra ℚ K where
  carrier := Y.w461946 b q
  mul_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.w667821 b).mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.w667821 b).add_mem ((Y.w667821 b).mul_mem s₂.2 h₁) ((Y.w667821 b).mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' := by
    intro r
    refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
    simpa using (Y.w667821 b).algebraMap_mem r

private lemma w713843 {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.w667821 b)} {z : K} (hz : z ∈ Y.w667821 b) : z ∈ w362052 Y b q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hz⟩

private lemma w537807 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.w667821 b))
    (i : Fin (Y.M + 1)) :
    Y.x i / Y.x b ∈ w362052 Y b q :=
  w713843 Y (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma w562659 {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.w667821 b)} {a : K}
    (ha : a ∈ w362052 Y b q) : a⁻¹ ∈ w362052 Y b q ∨
      ∀ c ∈ w362052 Y b q, (1 + c * a)⁻¹ ∈ w362052 Y b q := by
  obtain ⟨s, hs, hsa⟩ := ha
  by_cases hα : (⟨_, hsa⟩ : Y.w667821 b) ∈ q.asIdeal
  · right
    rintro c ⟨s', hs', w890153⟩
    by_cases h0 : 1 + c * a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨s * s' + ⟨_, w890153⟩ * ⟨_, hsa⟩, fun h => ?_, ?_⟩
    · have := q.asIdeal.sub_mem h (q.asIdeal.mul_mem_left ⟨_, w890153⟩ hα)
      rw [add_sub_cancel_right] at this
      exact (q.isPrime.mem_or_mem this).elim hs hs'
    · show ((s : K) * s' + (s' * c) * (s * a)) * (1 + c * a)⁻¹ ∈ Y.w667821 b
      rw [show ((s : K) * s' + (s' * c) * (s * a)) = s * s' * (1 + c * a) by ring, mul_assoc,
        mul_inv_cancel₀ h0, mul_one]
      exact (Y.w667821 b).mul_mem s.2 s'.2
  · left
    by_cases h0 : a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨⟨_, hsa⟩, hα, ?_⟩
    show (s : K) * a * a⁻¹ ∈ Y.w667821 b
    rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
    exact s.2

end LocalRing

private lemma w589371 (E : IntermediateField ℚ w498825) (hx : w374815 ∈ E)
    (r : RatFunc ℚ) : algebraMap (RatFunc ℚ) w498825 r ∈ E := by
  have w724196 : ∀ p : ℚ[X],
      algebraMap (RatFunc ℚ) w498825 (algebraMap ℚ[X] (RatFunc ℚ) p) ∈ E := by
    intro p
    rw [← IsScalarTower.algebraMap_apply]
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ ℚ[X] w498825]
      exact E.algebraMap_mem a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a _ =>
      rw [map_mul, map_pow, ← w979294, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℚ ℚ[X] w498825]
      exact E.mul_mem (E.algebraMap_mem a) (pow_mem hx _)
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact E.div_mem (w724196 _) (w724196 _)

private lemma w121875 :
    IntermediateField.adjoin ℚ (Set.range ![(1 : w498825), w374815, w374815 ^ 2, w437723]) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range ![(1 : w498825), w374815, w374815 ^ 2, w437723])
  have hx : w374815 ∈ E := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hy : w437723 ∈ E := IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
  suffices h : ∀ z, z ∈ E from eq_top_iff.mpr fun z _ => h z
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact w589371 E hx a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      exact E.mul_mem h hy

private noncomputable def w947659 : v827334 ℚ w498825 where
  M := 3
  x := ![1, w374815, w374815 ^ 2, w437723]
  x_zero := rfl
  x_ne := by
    intro b
    fin_cases b <;> simp [w606215, w221029]
  w501751 := w121875

private lemma w519875 (i : Fin 2) (b : Fin (w947659.M + 1))
    (q : PrimeSpectrum (w947659.w667821 b)) :
    w818004 ℚ 1 1 (w947659.w461946 b q) (w226129 i) := by
  have hloc : ∀ a ∈ w362052 w947659 b q, a⁻¹ ∈ w362052 w947659 b q ∨
      ∀ c ∈ w362052 w947659 b q, (1 + c * a)⁻¹ ∈ w362052 w947659 b q :=
    fun a ha => w562659 w947659 ha
  have hg := w537807 w947659 b q
  show w818004 ℚ 1 1 (w362052 w947659 b q : Set w498825) _
  set S := w362052 w947659 b q
  fin_cases b
  · have h1 : w374815 / 1 ∈ S := hg 1
    have h3 : w437723 / 1 ∈ S := hg 3
    rw [div_one] at h1 h3
    exact w428990 S hloc h1 h3 i
  · have h2 : w374815 ^ 2 / w374815 ∈ S := hg 2
    have h3 : w437723 / w374815 ∈ S := hg 3
    have hx : w374815 ∈ S := by rwa [pow_two, mul_div_cancel_right₀ _ w606215] at h2
    have hy : w437723 ∈ S := by
      have := S.mul_mem h3 hx
      rwa [div_mul_cancel₀ _ w606215] at this
    exact w428990 S hloc hx hy i
  · have h0 : 1 / w374815 ^ 2 ∈ S := hg 0
    have h3 : w437723 / w374815 ^ 2 ∈ S := hg 3
    have hx : w374815 ∈ S := by
      have := S.sub_mem (pow_mem h3 2) (pow_mem h0 2)
      convert this using 1
      field_simp [w606215]
      linear_combination -w697611
    have hy : w437723 ∈ S := by
      have := S.mul_mem h3 (pow_mem hx 2)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 w606215)] at this
    exact w428990 S hloc hx hy i
  · have h0 : 1 / w437723 ∈ S := hg 0
    have h1 : w374815 / w437723 ∈ S := hg 1
    have h2 : w374815 ^ 2 / w437723 ∈ S := hg 2
    rw [one_div] at h0
    rcases hloc _ h0 with h | h
    · rw [inv_inv] at h
      have hx : w374815 ∈ S := by
        have := S.mul_mem h1 h
        rwa [div_mul_cancel₀ _ w221029] at this
      exact w428990 S hloc hx h i
    · refine w078779 S (by rwa [w975244, ← div_eq_mul_inv]) (h _ (S.neg_mem h0))
        (h _ (S.smul_mem h0 _)) i

public theorem w035857 : w965742 := by
  refine ⟨w498825, inferInstance, inferInstance, w947659,
    ⟨fun _ => w374815, w262249⟩, 1, w226129, ⟨?_, fun _ => w374815,
      w262249.1, ?_⟩, fun i b q => w519875 i b q⟩
  · intro h
    have h' := congrArg w660317 h
    rw [map_zero] at h'
    change w660317 (w437723⁻¹ • w193970 w374815) = 0 at h'
    rw [LinearMap.map_smul, w864555, w978572, smul_eq_mul, mul_one] at h'
    exact inv_ne_zero w221029 h'
  · intro i
    fin_cases i
    show (w374815 * w437723⁻¹) • w193970 w374815 = w374815 • w437723⁻¹ • w193970 w374815
    rw [smul_smul]

end w439130.V.w052580

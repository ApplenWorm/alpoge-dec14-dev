module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
open Polynomial KaehlerDifferential
open scoped NNReal

namespace w290235

variable {F : Type} [Field F] [Algebra w687479 F] {g : ℕ} (v : Valuation F ℝ≥0) (T : Fin g → F)

def w130144 (ω : Ω[F⁄w687479]) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧ ω = ∑ i, a i • D w687479 F (T i)

variable {v T}

theorem w390933 : w130144 v T 0 := ⟨0, fun i => by simp, by simp⟩

theorem w130144.add {ω ω' : Ω[F⁄w687479]} (h : w130144 v T ω) (h' : w130144 v T ω') : w130144 v T (ω + ω') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨a + b, fun i => v.map_add_le (ha i) (hb i), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem w130144.smul {ω : Ω[F⁄w687479]} (h : w130144 v T ω) {c : F} (hc : v c ≤ 1) : w130144 v T (c • ω) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun i => c * a i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (ha i)
  · simp only [Finset.smul_sum, mul_smul]

theorem w130144.v480196 {ω : Ω[F⁄w687479]} (h : w130144 v T ω) : w130144 v T (-ω) := by
  simpa using h.smul (c := -1) (by simp)

theorem w475776 {ι : Type} (s : Finset ι) {ω : ι → Ω[F⁄w687479]} (h : ∀ i ∈ s, w130144 v T (ω i)) :
    w130144 v T (∑ i ∈ s, ω i) :=
  Finset.sum_induction _ _ (fun _ _ => w130144.add) w390933 h

variable (v T) in
def w225563 : Subring F where
  carrier := {f | v f ≤ 1 ∧ w130144 v T (D w687479 F f)}
  zero_mem' := ⟨by simp, by simpa using w390933⟩
  one_mem' := ⟨by simp, by simpa using w390933⟩
  add_mem' := fun ha hb => ⟨v.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.v480196⟩

theorem w798323 {f : F} : f ∈ w225563 v T ↔ v f ≤ 1 ∧ w130144 v T (D w687479 F f) := Iff.rfl

theorem w073161 {f b : F} (hf : v f ≤ 1) (hb : b ∈ w225563 v T) (hb1 : v b = 1)
    (hfb : f * b ∈ w225563 v T) : f ∈ w225563 v T := by
  refine ⟨hf, ?_⟩
  have w055743 : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D w687479 F f = b⁻¹ • (D w687479 F (f * b) - f • D w687479 F b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ w055743, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).v480196).smul (by rw [map_inv₀, hb1, inv_one])

theorem w616166 {i : Fin g} (h : v (T i) ≤ 1) : T i ∈ w225563 v T := by
  refine ⟨h, Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

theorem v621831 {c : w687479} (h : v (algebraMap w687479 F c) ≤ 1) : algebraMap w687479 F c ∈ w225563 v T :=
  ⟨h, by rw [Derivation.map_algebraMap]; exact w390933⟩

theorem w713358 {E : Type} [Field E] [Algebra E F] {p : E[X]} {y : F} (hy : y ∈ w225563 v T)
    (hp : ∀ i, algebraMap E F (p.coeff i) ∈ w225563 v T) : aeval y p ∈ w225563 v T := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hp i) (Subring.pow_mem _ hy _)

theorem w975931 {P : MvPolynomial (Fin g) w687479} (hT : ∀ i, T i ∈ w225563 v T)
    (hP : ∀ d, algebraMap w687479 F (P.coeff d) ∈ w225563 v T) : MvPolynomial.aeval T P ∈ w225563 v T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact Subring.sum_mem _ fun d _ =>
    Subring.mul_mem _ (hP d) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hT i) _)

theorem w686151 (p : F[X]) (y : F) : D w687479 F (p.eval y) =
    (p.derivative.eval y) • D w687479 F y + p.sum fun i c => y ^ i • D w687479 F c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add, add_smul, Polynomial.sum_add_index]
    · abel
    · intro i
      simp
    · intro i a b
      rw [map_add, smul_add]
  | monomial n c =>
    rw [eval_monomial, derivative_monomial, eval_monomial, Polynomial.sum_monomial_index]
    · rw [Derivation.leibniz, Derivation.leibniz_pow]
      congr 1
      simp only [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_assoc]
    · simp

theorem w967224 {s : w267866} (w618899 : w399005 s v)
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) w687479, (∀ d, s.v (a.coeff d) ≤ 1 ∧ s.v (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a)
    (htop : IntermediateField.adjoin w687479 (Set.range T) = ⊤) (hG : w549286 s.v v T) : w012146 v T := by
  have hmem : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X,
      ↓reduceIte, map_one] at this
    exact this.le
  refine ⟨⟨?_, ?_⟩, hmem, fun x hx => ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra w713276
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 w713276
    have h1 := hG p
    rw [hp, map_zero] at h1
    have h2 : s.v (p.coeff d) ≤ p.support.sup fun d => s.v (p.coeff d) :=
      Finset.le_sup (f := fun d => s.v (p.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1, nonpos_iff_eq_zero, Valuation.zero_iff] at h2
    exact hd h2
  · exact Module.Finite.of_equiv_equiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toRingEquiv.symm (RingEquiv.refl F)
      (by ext y; rfl)
  · have hT : ∀ i, T i ∈ w225563 v T := fun i => w616166 (hmem i)
    have hc : ∀ c : w687479, s.v c ≤ 1 → algebraMap w687479 F c ∈ w225563 v T := fun c hc =>
      v621831 (by rw [w618899.const]; exact hc)
    obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := w975931 hT fun d => hc _ (hab d).2
    have ha := w975931 hT fun d => hc _ (hab d).1
    exact (w073161 hx hb hb1 (hxb ▸ ha)).2

theorem w630474 {E : Type} [Field E] [Algebra w687479 E] [Algebra E F] [IsScalarTower w687479 E F]
    {v : Valuation F ℝ≥0} {y : F} {T : Fin g → E}
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧
      v (algebraMap E F (b.coeff i)) ≤ 1) ∧ v (aeval y b) = 1 ∧ x * aeval y b = aeval y a)
    (hy : w940079 E v y) (hT : w012146 (v.comap (algebraMap E F)) T) : w012146 v (algebraMap E F ∘ T) := by
  obtain ⟨w110784, w945118, hcoeff, w197245⟩ := hy
  set S := w225563 v (algebraMap E F ∘ T)
  have w639332 : ∀ e : E, v (algebraMap E F e) ≤ 1 → algebraMap E F e ∈ S := by
    intro e he
    obtain ⟨a, ha, hD⟩ := hT.span e he
    refine ⟨he, fun i => algebraMap E F (a i), fun i => ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map w687479 w687479 E F) hD
    rw [KaehlerDifferential.map_D, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, algebraMap_smul]
    rfl
  have hvy : v y ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have w295639 := minpoly.monic w110784
    have hn := minpoly.natDegree_pos w110784
    have h0 : aeval y (minpoly E y) = 0 := minpoly.aeval E y
    rw [aeval_eq_sum_range, Finset.sum_range_succ, w295639.coeff_natDegree, one_smul] at h0
    have h1 := eq_neg_of_add_eq_zero_right h0
    have h2 : v (y ^ (minpoly E y).natDegree) ≤ v y ^ ((minpoly E y).natDegree - 1) := by
      rw [h1, Valuation.map_neg]
      refine v.map_sum_le fun i hi => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      have hi' : i ≤ (minpoly E y).natDegree - 1 := by
        have := Finset.mem_range.1 hi
        omega
      calc v (algebraMap E F ((minpoly E y).coeff i)) * v y ^ i ≤ 1 * v y ^ ((minpoly E y).natDegree - 1) :=
            mul_le_mul' (hcoeff i) (pow_le_pow_right₀ hlt.le hi')
        _ = _ := one_mul _
    rw [map_pow] at h2
    exact absurd h2 (not_le.2 (pow_lt_pow_right₀ hlt (by omega)))
  have w215061 : w130144 v (algebraMap E F ∘ T) (D w687479 F y) := by
    have h := w686151 ((minpoly E y).map (algebraMap E F)) y
    rw [eval_map_algebraMap, minpoly.aeval, map_zero, derivative_map, eval_map_algebraMap] at h
    have hu : aeval y (derivative (minpoly E y)) ≠ 0 := by
      intro h'
      rw [h'] at w197245
      simp at w197245
    have h' := eq_neg_of_add_eq_zero_left h.symm
    have w641330 : D w687479 F y = (aeval y (derivative (minpoly E y)))⁻¹ •
        -(((minpoly E y).map (algebraMap E F)).sum fun i c => y ^ i • D w687479 F c) := by
      rw [← h', smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [w641330]
    refine w130144.smul (w130144.v480196 ?_) (by rw [map_inv₀, w197245, inv_one])
    rw [Polynomial.sum_def]
    refine w475776 _ fun i _ => ?_
    rw [coeff_map]
    exact (w639332 _ (hcoeff i)).2.smul (by rw [map_pow]; exact pow_le_one' hvy _)
  have hyS : y ∈ S := ⟨hvy, w215061⟩
  refine ⟨⟨hT.basis.1.map' (f := IsScalarTower.toAlgHom w687479 E F) (algebraMap E F).injective, ?_⟩,
    fun i => hT.mem i, fun x hx => ?_⟩
  · haveI : FiniteDimensional E F := by
      have := IntermediateField.adjoin.finiteDimensional w110784
      rw [w945118] at this
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    set K := IntermediateField.adjoin w687479 (Set.range T)
    haveI : FiniteDimensional K E := hT.basis.2
    have hK : K.map (IsScalarTower.toAlgHom w687479 E F) =
        IntermediateField.adjoin w687479 (Set.range (algebraMap E F ∘ T)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    haveI : Module.Finite K F := Module.Finite.trans E F
    rw [← hK]
    exact Module.Finite.of_equiv_equiv (IntermediateField.equivMap K (IsScalarTower.toAlgHom w687479 E F)).toRingEquiv
      (RingEquiv.refl F) (by ext k; rfl)
  · obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := w713358 hyS fun i => w639332 _ (hab i).2
    have ha := w713358 hyS fun i => w639332 _ (hab i).1
    exact (w073161 hx hb hb1 (hxb ▸ ha)).2

end w290235

public theorem w096456 : w159968 := by
  intro _ w095606 w282145 w203611
  refine ⟨?_, ?_⟩
  · intro E F _ _ _ _ _ _ s v y g T w618899 hy hT
    exact w290235.w630474 (w203611 E F s v y w618899 hy).2 hy hT
  · intro F _ _ s v g T htop hG
    obtain ⟨w618899, hrep⟩ := w282145 w687479 F g T s s.v v (w095606 s).1 htop hG
    exact w290235.w967224 w618899 hrep htop hG

end w439130.w611278.Dual

import P.M76001

noncomputable section
namespace w439130.v240138.w558538
open w563048.V IsLocalRing Polynomial IntermediateField Module

theorem w597593 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (S : Subring R) (M : Matrix ι ι R)
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hM _ _) _

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w075722 (β : Basis ι K⟮f⟯ L) (hB : (Algebra.traceForm K⟮f⟯ L).Nondegenerate) (a : ι) (w : L) :
    Algebra.trace K⟮f⟯ L ((Algebra.traceForm K⟮f⟯ L).dualBasis hB β a * w) = β.repr w a := by
  conv_lhs => rw [← β.sum_repr w]
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, LinearMap.map_smul, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
  simp

variable [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w380274) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem w704686 (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (β' : ι → L)
    (w637352 : ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a)
    (w734129 : ∀ x, (∀ V ∈ w037300 W f, x ∈ V.V) → ∀ a, ∀ V ∈ w037300 W f, (β.repr x a : L) ∈ V.V)
    (a : ι) :
    ∀ V ∈ w037300 W f, β' a ∈ V.V := by
  classical
  have cl := h.closure K L W hW f hf
  by_contra hc
  push_neg at hc
  obtain ⟨w844658, hV1, hy1⟩ := hc
  have w253539 : β' a ≠ 0 := fun e => hy1 (e ▸ w844658.V.zero_mem)
  obtain ⟨t, t0, ht, w105420, hV0, h1⟩ := v563462 h hW cl.1 cl.2.1 w253539
  have w344057 : W.valuation t⁻¹ < 1 := by
    refine (v893886 W (inv_ne_zero t0)).2 ?_
    rw [inv_inv]; intro w731930; apply hy1
    have := w844658.V.mul_mem _ _ (ht w844658 hV1) ((w509576 w844658 t).2 w731930)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this
  obtain ⟨p, hp1, w840784⟩ := cl.2.2.2.2.2.2.1 (β' a / algebraMap K L t) ht
  set y' := aeval f p * (β' a / algebraMap K L t) with w132041
  have w727509 : w105420.V.valuation y' = 1 := by rw [w132041, Valuation.map_mul, hp1 w105420 hV0, h1, one_mul]
  refine (w502806 h hW hf y' w840784 ?_ w105420 hV0).ne w727509
  intro b hb q n hq
  obtain ⟨q', hq', w082384⟩ := cl.2.2.2.2.2.1 _ (mul_mem w840784 hb)
  have qq : q = q' :=
    (transcendental_iff_injective.1 hf) ((w412264 h hW hf hq).symm.trans (w412264 h hW hf hq'))
  subst qq
  refine (w721925 h hW hf hV0 w082384).1 ?_ n
  rw [← w412264 h hW hf hq]
  have e0 : y' * b = (aeval (AdjoinSimple.gen K f) p * algebraMap K K⟮f⟯ t⁻¹) • (β' a * b) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, w132041, map_inv₀]
    ring
  rw [e0, LinearMap.map_smul, w637352, smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_mul,
    AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, mul_comm (aeval f p), mul_assoc]
  exact w986015 w105420.V ((w314917 w105420 _).2 w344057) (w105420.V.mul_mem _ _
    ((w105420.V.valuation_le_one_iff _).1 (hp1 w105420 hV0).le) (w734129 b (w839099 h hW hf hb) a w105420 hV0))

theorem w305521 (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (w393177 : ∀ a, β a ∈ w163803 W.toSubring f)
    (w734129 : ∀ x, (∀ V ∈ w037300 W f, x ∈ V.V) → ∀ a, ∀ V ∈ w037300 W f, (β.repr x a : L) ∈ V.V) :
    ∀ V ∈ w037300 W f,
      V.V.valuation ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) = 1 := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := w275895 hf
  have hB := traceForm_nondegenerate K⟮f⟯ L
  obtain ⟨β', w637352⟩ : ∃ β' : ι → L, ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a :=
    ⟨_, w075722 β hB⟩
  have w914208 : (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)) *
      (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β' a * β' c)) = 1 := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have w694113 : β' c = ∑ b, Algebra.trace K⟮f⟯ L (β' b * β' c) • β b := by
      simp_rw [w637352]; exact (β.sum_repr (β' c)).symm
    calc ∑ b, Algebra.trace K⟮f⟯ L (β a * β b) * Algebra.trace K⟮f⟯ L (β' b * β' c) =
        Algebra.trace K⟮f⟯ L (β a * β' c) := by
          conv_rhs => rw [w694113]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
      _ = if a = c then 1 else 0 := by rw [mul_comm, w637352, β.repr_self, Finsupp.single_apply]
  intro V hV
  have w285140 : ∀ a, β' a ∈ V.V := fun a => w704686 h hW hf β β' w637352 w734129 a V hV
  have bV : ∀ a, β a ∈ V.V := fun a => w839099 h hW hf (w393177 a) V hV
  have mem : ∀ y : ι → L, (∀ a, ∀ V ∈ w037300 W f, y a ∈ V.V) →
      (((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (y a * y c)).det : K⟮f⟯) : L) ∈ V.V := by
    intro y hy
    rw [← IntermediateField.algebraMap_apply, RingHom.map_det]
    exact w597593 V.V.toSubring _ fun a c => w662753 h hW hf
      (fun V' hV' => V'.V.mul_mem _ _ (hy a V' hV') (hy c V' hV')) hV
  have h1 := congrArg (fun x : K⟮f⟯ => V.V.valuation (x : L)) (congrArg Matrix.det w914208)
  simp only [Matrix.det_mul, Matrix.det_one, IntermediateField.coe_mul, IntermediateField.coe_one,
    Valuation.map_mul, Valuation.map_one] at h1
  have mG := mem β fun a V' hV' => w839099 h hW hf (w393177 a) V' hV'
  have w883187 := mem β' fun a V' hV' => w704686 h hW hf β β' w637352 w734129 a V' hV'
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 mG) ?_
  calc (1 : _) = _ := h1.symm
    _ ≤ _ := mul_le_of_le_one_right' ((V.V.valuation_le_one_iff _).2 w883187)

end w439130.v240138.w558538

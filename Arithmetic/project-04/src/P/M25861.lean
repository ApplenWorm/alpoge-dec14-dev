import Mathlib
set_option autoImplicit false

namespace w740347.w196953.N
open MvPolynomial IntermediateField Set Function Submodule
noncomputable section
variable {Ω R σ α β : Type} [Field Ω] [Field R] [Algebra Ω R] {x : σ → R} {g : R} {d : ℕ}
theorem w675248 : g ∈ span Ω (range x) ^ d ↔ ∃ P : MvPolynomial σ Ω, P.IsHomogeneous d ∧ aeval x P = g := by
  rw [show span Ω (range x) = (homogeneousSubmodule σ Ω 1).map (aeval x).toLinearMap by
    rw [homogeneousSubmodule_one_eq_span_X, map_span, ← range_comp]
    exact congrArg (span Ω <| range ·) (_root_.funext fun i => (aeval_X x i).symm), ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl
theorem w468190 [Fintype β] {I : Ideal (MvPolynomial σ Ω)} (h : ∀ P : MvPolynomial σ Ω, P.IsHomogeneous d → aeval x P = 0 → P ∈ I)
    {p : α → MvPolynomial σ Ω} {q : β → MvPolynomial σ Ω} (a : ∀ i, (p i).IsHomogeneous d) (b : ∀ i, (q i).IsHomogeneous d)
    (l : ∀ i, aeval x (p i) ∈ span Ω (range fun j => aeval x (q j))) :
    span Ω (range fun i => Ideal.Quotient.mk I (p i)) ≤ span Ω (range fun j => Ideal.Quotient.mk I (q j)) :=
  span_le.2 (range_subset_iff.2 fun i => by
    obtain ⟨c, e⟩ := (mem_span_range_iff_exists_fun Ω).1 (l i)
    rw [Ideal.Quotient.eq.2 (h (p i - ∑ j, c j • q j) ((a i).sub (IsHomogeneous.sum _ _ _ fun j _ =>
      (homogeneousSubmodule σ Ω d).smul_mem _ (b j))) (by simp only [map_sub, map_sum, map_smul, e, sub_self])), map_sum]
    exact sum_mem fun j _ => Submodule.smul_mem _ (c j) (subset_span (mem_range_self j)))
theorem w554289 [Fintype α] [DecidableEq α] (G : α → R) {M : Set R} (n : M.Nonempty) (h : span Ω M = span Ω (range G)) :
    ∃ C : Matrix α α Ω, C.det ≠ 0 ∧ ∀ J, ∑ J', C J J' • G J' ∈ M := by
  have r := (Fintype.range_linearCombination Ω G).trans h.symm
  have t := span_preimage_eq (f := Fintype.linearCombination Ω G) n (subset_span.trans r.ge)
  rw [← r, ← Submodule.map_top, eq_top_iff.2 (le_comap_map _ ⊤)] at t
  obtain ⟨f, f1, -, w207706⟩ := exists_fun_fin_finrank_span_eq Ω (Fintype.linearCombination Ω G ⁻¹' M)
  let e := Fintype.equivFinOfCardEq (show Fintype.card α = Module.finrank Ω (span Ω (Fintype.linearCombination Ω G ⁻¹' M)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  exact ⟨Matrix.of (f ∘ e), ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1
    (w207706.comp e e.injective))).ne_zero, fun J => f1 (e J)⟩
theorem w970647 {L : Type} [Field L] [Algebra Ω L] [Fintype α] (ι : α → R →ₐ[Ω] L) (g : β → R) :
    ∏ i, (span Ω (range g)).map (ι i).toLinearMap = span Ω (range fun J : α → β => ∏ i, ι i (g (J i))) := by
  simp only [map_span, ← range_comp]
  rw [prod_span]
  refine congrArg _ (Set.ext fun a => (mem_fintype_prod _ a).trans ⟨fun ⟨u, v, w⟩ => ?_, fun ⟨J, w⟩ => ⟨_, fun i => ⟨J i, rfl⟩, w⟩⟩)
  choose J e using v
  exact ⟨J, (Finset.prod_congr rfl fun i _ => e i).trans w⟩
theorem v042171 {k : Type} [Field k] [Algebra k Ω] [Algebra k R] [IsScalarTower k Ω R] {t : α → Ω} {v : β → R} (a : IsTranscendenceBasis k t)
    (b : IsTranscendenceBasis Ω v) : IsTranscendenceBasis k (Sum.elim (algebraMap Ω R ∘ t) v) := by
  convert (isTranscendenceBasis_equiv (Equiv.sumComm α β)).2 (a.sumElim_comp b) using 1
  exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
theorem v072991 [Finite σ] (Y : Type) [Field Y] [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] (t : adjoin Ω (range x) = ⊤)
    (i : ∀ j, IsIntegral Y (x j)) (o : 1 ≤ span Ω (range x)) : FiniteDimensional Y R ∧ ∃ (D d : ℕ) (m : Fin D → R),
      LinearIndependent Y m ∧ span Y (range m) = ⊤ ∧ ∀ l, m l ∈ span Ω (range x) ^ d := by
  have a : Subalgebra.toSubmodule (Algebra.adjoin Y (range x)) = ⊤ := by
    rw [← adjoin_toSubalgebra_of_isAlgebraic (forall_mem_range.2 fun j => (i j).isAlgebraic), adjoin_eq_top_of_adjoin_eq_top Ω t]
    rfl
  have f : FiniteDimensional Y R := ⟨a ▸ _root_.fg_adjoin_of_finite (finite_range x) (forall_mem_range.2 i)⟩
  obtain ⟨m, m1, w066881, w894543⟩ := exists_fun_fin_finrank_span_eq Y (Submonoid.closure (range x) : Set R)
  have c : ∀ g ∈ Submonoid.closure (range x), ∃ d, g ∈ span Ω (range x) ^ d := fun g h => by
    induction h using Submonoid.closure_induction with
    | mem g h => exact ⟨1, by rw [pow_one]; exact subset_span h⟩
    | one => exact ⟨1, by rw [pow_one]; exact one_le.1 o⟩
    | mul _ _ _ _ u v => exact u.elim fun d u => v.elim fun e v => ⟨d + e, by rw [pow_add]; exact mul_mem_mul u v⟩
  choose d hd using fun l => c _ (m1 l)
  exact ⟨f, _, Finset.univ.sup d, m, w894543, w066881.trans ((Algebra.adjoin_eq_span Y _).symm.trans a),
    fun l => pow_le_pow_right' o (Finset.le_sup (Finset.mem_univ l)) (hd l)⟩
theorem w221738 [CharZero Ω] {k : Type} [Field k] [Algebra k R] (S : IntermediateField k R) [FiniteDimensional S R]
    (h : ∀ a ∈ S, a ∈ range (algebraMap Ω R)) : Algebra.trace Ω R 1 ≠ 0 := by
  obtain ⟨s, e⟩ := Module.Finite.fg_top (R := S) (M := R)
  have : FiniteDimensional Ω R := ⟨s, eq_top_iff.2 fun a m => by
    clear m
    induction e.ge (Submodule.mem_top (x := a)) using span_induction with
    | mem a m => exact subset_span m
    | zero => exact zero_mem _
    | add _ _ _ _ u v => exact add_mem u v
    | smul c a _ u =>
      obtain ⟨b, q⟩ := h _ c.2
      rw [show c • a = b • a from (congrArg (· * a) q.symm).trans (Algebra.smul_def b a).symm]
      exact Submodule.smul_mem _ b u⟩
  rw [← map_one (algebraMap Ω R), Algebra.trace_algebraMap, nsmul_one]
  exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'
theorem w635405 (h : ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → g ∈ O) : IsIntegral Ω g := by
  have := (iInf_valuationSubring_superset (s := (algebraMap Ω R).range)).le (Subring.mem_iInf.2 fun V => h V.1 fun c => V.2 (RingHom.mem_range_self _ c))
  rw [Subring.closure_eq] at this
  obtain ⟨p, a, b⟩ := this
  obtain ⟨q, rfl, -, c⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts p).2
    (Polynomial.map_surjective _ (algebraMap Ω R).rangeRestrict_surjective p)) a
  exact ⟨q, c, (Polynomial.eval₂_map _ _ _).symm.trans b⟩
theorem w343748 {l : α → R} (h : IsIntegral (Algebra.adjoin Ω (range l)) g) :
    ∃ p : Polynomial (MvPolynomial α Ω), p.Monic ∧ p.eval₂ (aeval l).toRingHom g = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨p, a, b⟩ := h
  obtain ⟨q, rfl, -, c⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts p).2
    (Polynomial.map_surjective (aeval (R := Ω) l).rangeRestrict.toRingHom (aeval l).rangeRestrict_surjective p)) a
  exact ⟨q, c, (Polynomial.eval₂_map _ _ _).symm.trans b⟩
theorem v439092 (I : Ideal (MvPolynomial σ Ω)) [I.IsPrime] : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (ξ : σ → K),
    (∀ P, aeval ξ P = 0 ↔ P ∈ I) ∧ adjoin Ω (range ξ) = ⊤ ∧ Algebra.trdeg Ω K = Algebra.trdeg Ω (MvPolynomial σ Ω ⧸ I) := by
  let A := MvPolynomial σ Ω ⧸ I
  let ξ : σ → FractionRing A := fun j => algebraMap A _ (Ideal.Quotient.mk I (X j))
  have e : ∀ Q : MvPolynomial σ Ω, aeval ξ Q = algebraMap A _ (Ideal.Quotient.mk I Q) := fun Q => DFunLike.congr_fun (algHom_ext
    (f := aeval ξ) (g := (IsScalarTower.toAlgHom Ω A _).comp (Ideal.Quotient.mkₐ Ω I)) fun j => aeval_X _ j) Q
  have := (faithfulSMul_iff_algebraMap_injective Ω A).2 (algebraMap Ω A).injective
  have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  refine ⟨_, _, _, ξ, fun P => by rw [e, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem], eq_top_iff.2 fun a _ => ?_,
    by rw [← trdeg_add_eq Ω A, trdeg_eq_zero (R := A), add_zero]⟩
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := A) a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (mem_adjoin_range_iff Ω ξ _).2 ⟨p, q, by rw [e, e]⟩
theorem v387518 {L : Type} [Field L] (ψ : R →+* L) (O : ValuationSubring L) {a b : R} :
    (O.comap ψ).valuation a < (O.comap ψ).valuation b ↔ O.valuation (ψ a) < O.valuation (ψ b) :=
  ((Valuation.isEquiv_iff_val_le_one (v' := O.valuation.comap ψ)).2 fun {c} =>
    ((O.comap ψ).valuation_le_one_iff c).trans (O.valuation_le_one_iff (ψ c)).symm).lt_iff_lt
end
end w740347.w196953.N

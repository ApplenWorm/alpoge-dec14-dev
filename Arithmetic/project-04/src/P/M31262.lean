import P.M99164

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w887204
open w772194 (v506607 w142498)

private theorem w575600 {u v : ℂ} (hu : u ≠ 0) (w573381 : v ≠ 0) :
    Real.log (‖u * v‖ ^ 2) = Real.log (‖u‖ ^ 2) + Real.log (‖v‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (by simpa using hu) (by simpa using w573381)]

private theorem w650411 {X : Type} {F : Set X} {f : X → ℂ} (hF : F.Finite) (h : ∀ x ∈ F, f x ≠ 0) :
    Real.log (‖∏ᶠ x ∈ F, f x‖ ^ 2) = ∑ᶠ x ∈ F, Real.log (‖f x‖ ^ 2) := by
  rw [finprod_mem_eq_finite_toFinset_prod _ hF, finsum_mem_eq_finite_toFinset_sum _ hF, norm_prod,
    ← Finset.prod_pow, Real.log_prod]
  intro x hx
  simpa using h x (hF.mem_toFinset.1 hx)

private theorem w149588 (s : Multiset ℂ) : ∃ a : ℂ →₀ ℝ, ∀ z, (s.map (z - ·)).prod ≠ 0 →
    Real.log (‖(s.map (z - ·)).prod‖ ^ 2) = a.sum fun β r => r * Real.log (‖z - β‖ ^ 2) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons β s ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨Finsupp.single β 1 + a, fun z hz => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons] at hz ⊢
    rw [w575600 (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz), ha z (right_ne_zero_of_mul hz),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), one_mul]

theorem w505417 {Q : Polynomial ℂ} (hQ : Q ≠ 0) : ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ z, Q.eval z ≠ 0 →
    Real.log (‖Q.eval z‖ ^ 2) = c + a.sum fun β r => r * Real.log (‖z - β‖ ^ 2) := by
  obtain ⟨a, ha⟩ := w149588 Q.roots
  refine ⟨a, Real.log (‖Q.leadingCoeff‖ ^ 2), fun z hz => ?_⟩
  rw [(IsAlgClosed.splits Q).eval_eq_prod_roots] at hz ⊢
  rw [w575600 (Polynomial.leadingCoeff_ne_zero.2 hQ) (right_ne_zero_of_mul hz),
    ha z (right_ne_zero_of_mul hz)]

variable {X : Type} [TopologicalSpace X] {C : w166840 X 1}

theorem w411007 (sh : w742713) (w097175 : w110100) (hC : C.w169128) {f : X → ℂ}
    (hf : C.w418478 f) : ∃ (m : ℕ) (Q : Polynomial ℂ), ∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0 →
      Q.eval z = MvPolynomial.eval (fun _ => z) C.Δ ^ m * ∏ᶠ x ∈ C.v288850 (fun _ => z), f x := by
  obtain ⟨a, P, hP⟩ := (w097175 1 X C hC).2.2.2.1 f hf
  obtain ⟨Q, -, -, hQ⟩ := v728938.w287431 (P.coeff 0)
  refine ⟨a * C.v957260, (-1) ^ C.v957260 * Q, fun z hz => ?_⟩
  have hfin := hC.2.2.2 fun _ => z
  have h := hP _ hz 0
  rw [Polynomial.eval₂_at_zero, hQ, finprod_mem_eq_finite_toFinset_prod _ hfin] at h
  simp only [zero_sub, ← neg_mul, Finset.prod_mul_distrib, Finset.prod_const] at h
  rw [← ncard_eq_toFinset_card _ hfin, (sh 1 X C hC).2.1 _ hz] at h
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin, Polynomial.eval_mul, h, ← mul_assoc, pow_mul]
  simp [← mul_pow]

theorem w371628 (sh : w742713) (w097175 : w110100) (hC : C.w169128) {f : X → ℂ} (hf : C.w418478 f)
    {z₀ : ℂ} (hz₀ : MvPolynomial.eval (fun _ => z₀) C.Δ ≠ 0) (h₀ : ∀ x ∈ C.v288850 (fun _ => z₀), f x ≠ 0) :
    C.w580764 (fun x => Real.log (‖f x‖ ^ 2)) 0 ∧ {z : ℂ | ∃ x ∈ C.v288850 (fun _ => z), f x = 0}.Finite := by
  obtain ⟨m, Q, hQ⟩ := w411007 sh w097175 hC hf
  obtain ⟨D, w341762, -, hD⟩ := v728938.w287431 C.Δ
  have w728137 : ∀ z : ℂ, ∏ᶠ x ∈ C.v288850 (fun _ => z), f x ≠ 0 ↔ ∀ x ∈ C.v288850 (fun _ => z), f x ≠ 0 := fun z => by
    rw [finprod_mem_eq_finite_toFinset_prod _ (hC.2.2.2 _), Finset.prod_ne_zero_iff]
    simp only [Finite.mem_toFinset]
  have w686030 : Q ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero m hz₀) ((w728137 z₀).2 h₀) ((hQ z₀ hz₀).symm.trans Polynomial.eval_zero)
  obtain ⟨a, c, ha⟩ := w505417 w686030
  obtain ⟨b, d, hb⟩ := w505417 (w341762 hC.1)
  have hroots : {z : ℂ | Q.eval z = 0}.Finite := Polynomial.finite_setOfPred_isRoot w686030
  refine ⟨(w036486 hC.1).2 ⟨a - (m : ℝ) • b, |c - m * d|, _,
    hroots.union (v728938.w067503 hC.1), fun z hz => le_of_eq ?_⟩, hroots.subset ?_⟩
  · simp only [mem_union, mem_ofPred_eq, not_or] at hz
    have h₁ := hQ z hz.2
    have h₂ : ∏ᶠ x ∈ C.v288850 (fun _ => z), f x ≠ 0 := right_ne_zero_of_mul (h₁ ▸ hz.1)
    have h₃ := ha z hz.1
    have h₄ := hb z (hD z ▸ hz.2)
    rw [h₁, w575600 (pow_ne_zero m hz.2) h₂, norm_pow, ← pow_mul, mul_comm m, pow_mul, Real.log_pow, hD, h₄,
      w650411 (hC.2.2.2 _) ((w728137 z).1 h₂)] at h₃
    rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _, Finsupp.sum_smul_index' fun _ => zero_mul _]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
    congr 1
    linarith
  · rintro z ⟨x, hx, hfx⟩
    have hz : MvPolynomial.eval (fun _ => z) C.Δ ≠ 0 := by
      have := hC.2.1 x hx.1
      rwa [show C.p x = fun _ => z from hx.2] at this
    by_contra h
    exact (w728137 z).1 (right_ne_zero_of_mul fun e => h ((hQ z hz).trans e)) x hx hfx

end w439130.w705092.v776857.w887204

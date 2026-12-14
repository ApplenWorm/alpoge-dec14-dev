import Mathlib
import P.M33870
import P.M00242
import P.M01772
import P.M94325

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma w535440 {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ((x : ℝ) : ℂ) ^ z = exp ((Real.log x : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← ofReal_log hx.le]

open scoped Classical in
private noncomputable def w610594 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (v : InfinitePlace K) : ℂ :=
  (v.mult : ℂ) * s / 2 +
    (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)

omit [NumberField K] in
private lemma w444497 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (v : InfinitePlace K) : 0 < (w610594 A s v).re := by
  have hm : (0 : ℝ) < v.mult := by exact_mod_cast mult_pos
  unfold w610594
  split_ifs <;> simp <;> positivity

private lemma w475992 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) :
    w671936 A s a x = ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      ∏ v, (((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp (x v))) : ℝ) : ℂ) *
        exp (w610594 A s v * (x v : ℂ))) := by
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← ofReal_prod, ← Real.exp_sum, w671936,
    mul_assoc]
  congr 4
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

open scoped Classical in
private lemma w530125 (A : Finset {v : InfinitePlace K // v.IsReal}) (f : InfinitePlace K → ℂ) :
    ∑ v, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then f v else 0) =
      ∑ w ∈ A, f w.1 := by
  rw [← Finset.sum_filter, show ∑ w ∈ A, f w.1 = ∑ v ∈ A.map (Function.Embedding.subtype _), f v
    from (Finset.sum_map A (Function.Embedding.subtype _) f).symm]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨h, hA⟩
    exact ⟨_, hA, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩

private lemma w723779 {e : ℝ} (he : e ≠ 0) :
    ((e : ℝ) : ℂ) * exp (-((Real.log |e| : ℝ) : ℂ)) = w527396 e := by
  rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log (abs_pos.2 he), ← ofReal_mul]
  unfold w527396
  split_ifs with h
  · rw [abs_of_pos h, mul_inv_cancel₀ he, ofReal_one]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) he)]
    field_simp
    push_cast
    ring

private lemma w518242 (a : K) (ha : a ≠ 0) :
    Real.log (|Algebra.norm ℚ a| : ℝ) = ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v a) := by
  rw [← Rat.cast_abs, ← prod_eq_abs_norm, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Real.log_pow]
  · intro v _
    exact pow_ne_zero _ ((pos_iff (w := v)).2 ha).ne'

open scoped Classical in
private lemma w482326 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (ha : a ≠ 0) :
    ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      exp (∑ v, -(2 * (Real.log (v a) : ℂ) * w610594 A s v)) =
      w194233 A a * ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  have hN : (0 : ℝ) < (|Algebra.norm ℚ a| : ℝ) := by
    rw [← Rat.cast_abs, ← prod_eq_abs_norm]
    exact Finset.prod_pos fun v _ ↦ pow_pos ((pos_iff (w := v)).2 ha) _
  have hsum : ∑ v, -(2 * (Real.log (v a) : ℂ) * w610594 A s v) =
      ((Real.log (|Algebra.norm ℚ a| : ℝ) : ℝ) : ℂ) * (-s) +
        ∑ w ∈ A, -((Real.log |embedding_of_isReal w.2 a| : ℝ) : ℂ) := by
    rw [w518242 a ha]
    simp only [w610594, mul_add, neg_add, Finset.sum_add_distrib]
    congr 1
    · push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    · have : ∀ v : InfinitePlace K, -(2 * (Real.log (v a) : ℂ) *
          (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) =
          (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
            then -((Real.log (v a) : ℝ) : ℂ) else 0) := by
        intro v
        split_ifs <;> ring
      simp_rw [this]
      rw [w530125 A (fun v ↦ -((Real.log (v a) : ℝ) : ℂ))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
  rw [hsum, exp_add, w535440 hN, exp_sum, mul_comm (exp _), ← mul_assoc,
    ofReal_prod, ← Finset.prod_mul_distrib]
  congr 1
  unfold w194233
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  apply w723779
  rw [← norm_ne_zero_iff, norm_embedding_of_isReal]
  exact ((pos_iff (w := w.1)).2 ha).ne'

open scoped Classical in
private lemma w986963 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    ∏ v : InfinitePlace K, (((Real.pi * v.mult : ℝ) : ℂ) ^ (-w610594 A s v) * Gamma (w610594 A s v)) =
      (2 : ℂ)⁻¹ ^ nrComplexPlaces K * w956968 A s := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace K ↦ v.IsReal)]
  have hR : ∀ w : {v : InfinitePlace K // v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-w610594 A s w.1) * Gamma (w610594 A s w.1) =
        if w ∈ A then Gammaℝ (s + 1) else Gammaℝ s := by
    intro w
    have hex : (∃ h : w.1.IsReal, (⟨w.1, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) ↔ w ∈ A :=
      ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨w.2, h⟩⟩
    simp only [w610594, mult_isReal, hex]
    split_ifs
    · rw [Gammaℝ_def]; push_cast; ring_nf
    · rw [Gammaℝ_def]; push_cast; ring_nf
  have hC : ∀ w : {v : InfinitePlace K // ¬ v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-w610594 A s w.1) * Gamma (w610594 A s w.1) =
        Gammaℂ s / 2 := by
    intro w
    have hex : ¬ ∃ h : w.1.IsReal, (⟨w.1, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A :=
      fun ⟨h, _⟩ ↦ w.2 h
    have hm : w.1.mult = 2 := (not_isReal_iff_isComplex.1 w.2).mult_eq_two
    simp only [w610594, hm, hex, ite_false]
    rw [Gammaℂ_def]; push_cast; ring_nf
  simp_rw [hR, hC]
  have h1 : (Finset.univ.filter (fun w : {v : InfinitePlace K // v.IsReal} ↦ w ∈ A)) = A := by
    ext; simp
  have h2 : (Finset.univ.filter (fun w : {v : InfinitePlace K // v.IsReal} ↦ ¬ w ∈ A)).card =
      nrRealPlaces K - A.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun w : {v : InfinitePlace K // v.IsReal} ↦ w ∈ A)
    rw [h1, Finset.card_univ] at this
    unfold nrRealPlaces
    omega
  have h3 : Fintype.card {v : InfinitePlace K // ¬ v.IsReal} = nrComplexPlaces K :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const, h1, h2,
    Finset.card_univ, h3, w956968, div_eq_mul_inv, mul_pow]
  ring

theorem w886816 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (hs : 0 < s.re)
    (a : K) (ha : a ≠ 0) :
    Integrable (w671936 A s a) ∧
    ∫ x, w671936 A s a x = (2 : ℂ)⁻¹ ^ nrComplexPlaces K * w956968 A s * w194233 A a *
      ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  have hva : ∀ v : InfinitePlace K, 0 < v a := fun v ↦ (pos_iff (w := v)).2 ha
  have hc : ∀ v : InfinitePlace K, 0 < Real.pi * v.mult * v a ^ 2 := fun v ↦ by
    have : (0 : ℝ) < v.mult := by exact_mod_cast mult_pos
    have := hva v
    positivity
  have hf := fun v : InfinitePlace K ↦
    w451357 _ (hc v) (w610594 A s v) (w444497 A s hs v)
  have hk : w671936 A s a = fun x ↦ ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      ∏ v, (fun v (ξ : ℝ) ↦ ((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp ξ)) : ℝ) : ℂ) *
        exp (w610594 A s v * (ξ : ℂ))) v (x v) :=
    funext (w475992 A s a)
  rw [hk]
  refine ⟨(Integrable.fintype_prod (fun v ↦ (hf v).1)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ : InfinitePlace K ↦ ℝ)
    (fun v (ξ : ℝ) ↦ ((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp ξ)) : ℝ) : ℂ) *
        exp (w610594 A s v * (ξ : ℂ)))]
  simp_rw [fun v ↦ (hf v).2]
  have hsplit : ∀ v : InfinitePlace K,
      ((Real.pi * v.mult * v a ^ 2 : ℝ) : ℂ) ^ (-w610594 A s v) * Gamma (w610594 A s v) =
        (((Real.pi * v.mult : ℝ) : ℂ) ^ (-w610594 A s v) * Gamma (w610594 A s v)) *
          exp (-(2 * (Real.log (v a) : ℂ) * w610594 A s v)) := by
    intro v
    have h1 : (0 : ℝ) < Real.pi * v.mult := by
      have : (0 : ℝ) < v.mult := by exact_mod_cast mult_pos
      positivity
    rw [w535440 (hc v), w535440 h1,
      Real.log_mul h1.ne' (pow_ne_zero _ (hva v).ne'), Real.log_pow]
    push_cast
    rw [mul_right_comm _ (Gamma _), ← exp_add]
    ring_nf
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, w986963, ← exp_sum, mul_left_comm, w482326 A s a ha]
  ring

end w838313

end v648205

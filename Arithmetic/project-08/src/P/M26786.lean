import P.M06805
import P.M45309
import Mathlib.RingTheory.Valuation.LocalSubring

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w856997 (φ f : K) : IsIntegral (Algebra.adjoin k {φ}) f ↔
    ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → φ ∈ P → f ∈ P := by
  have key : ∀ P : ValuationSubring K, (Algebra.adjoin k {φ} : Set K) ⊆ P.toSubring ↔
      (∀ a, algebraMap k K a ∈ P) ∧ φ ∈ P := fun P =>
    ⟨fun h => ⟨fun a => h (Subalgebra.algebraMap_mem _ a), h (Algebra.subset_adjoin rfl)⟩, fun h x hx => by
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hx ▸ h.2
      | algebraMap a => exact h.1 a
      | add x y _ _ hx hy => exact P.add_mem _ _ hx hy
      | mul x y _ _ hx hy => exact P.mul_mem _ _ hx hy⟩
  have h := SetLike.ext_iff.1 (iInf_valuationSubring_superset (s := (Algebra.adjoin k {φ} : Set K))) f
  have e : Subring.closure (Algebra.adjoin k {φ} : Set K) = (Algebra.adjoin k {φ}).toSubring :=
    Subring.closure_eq (Algebra.adjoin k {φ}).toSubring
  rw [e, Subring.mem_iInf] at h
  refine Iff.trans h.symm ⟨fun H P h1 h2 => H ⟨P, (key P).2 ⟨h1, h2⟩⟩, fun H P => ?_⟩
  exact H P.1 ((key _).1 P.2).1 ((key _).1 P.2).2

theorem w719892 {g : ℕ} (h : w782387 k K g) {f : K}
    (hf : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → f ∈ P) : f ∈ (algebraMap k K).range := by
  by_contra hn
  have : Algebra.IsIntegral k (Algebra.adjoin k {(0 : K)}) :=
    Algebra.IsIntegral.adjoin fun x hx => hx ▸ isIntegral_zero
  exact (h.2 f hn).1 (isIntegral_trans f ((w856997 0 f).2 fun P hP _ => hf P hP) :
    IsIntegral k f).isAlgebraic

variable (j : K →ₐ[k] k⸨X⸩)

theorem w233286 (a : k) : (j (algebraMap k K a)).order = 0 := by
  rw [j.commutes, w541206.w752861]
  exact HahnSeries.order_C

theorem w962864 {f h : K} (hf : f ≠ 0) (hh : h ≠ 0) : (j (f * h)).order = (j f).order + (j h).order := by
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero j).2 hf) ((map_ne_zero j).2 hh)]

theorem w205033 (f : K) : (j f⁻¹).order = -(j f).order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · have := w962864 j hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at this
    omega

theorem w338345 (f : K) (m : ℕ) : (j (f ^ m)).order = m * (j f).order := by
  rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]

theorem w098366 (x : k⸨X⸩) : 0 ≤ x.order ↔ ∀ i < 0, x.coeff i = 0 := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · exact HahnSeries.le_order_iff_forall h

theorem w548217 : ∃ P : ValuationSubring K, ∀ y, y ∈ P ↔ 0 ≤ (j y).order := by
  refine ⟨⟨{ carrier := {y | 0 ≤ (j y).order}
             mul_mem' := fun {a b} ha hb => ?_
             one_mem' := by simp
             add_mem' := fun {a b} ha hb => ?_
             zero_mem' := by simp
             neg_mem' := fun {a} ha => by simpa using ha }, fun x => ?_⟩, fun _ => Iff.rfl⟩
  · obtain rfl | h := eq_or_ne a 0
    · simp
    obtain rfl | h' := eq_or_ne b 0
    · simp
    exact (add_nonneg ha hb).trans_eq (w962864 j h h').symm
  · simp only [Set.mem_ofPred_eq, w098366] at ha hb ⊢
    intro i hi
    simp [ha i hi, hb i hi]
  · change 0 ≤ (j x).order ∨ 0 ≤ (j x⁻¹).order
    rw [w205033]
    omega

theorem w065115 {y : K} (hy : 0 ≤ (j y).order) :
    ∃ a, y = algebraMap k K a ∨ 0 < (j (y - algebraMap k K a)).order := by
  refine ⟨(j y).coeff 0, or_iff_not_imp_left.2 fun h => ?_⟩
  refine (HahnSeries.le_order_iff_forall (i := 1) ((map_ne_zero j).2 (sub_ne_zero.2 h))).2 fun i hi => ?_
  rw [map_sub, j.commutes, w541206.w752861, HahnSeries.coeff_sub, HahnSeries.coeff_single]
  split_ifs with h0
  · simp [h0]
  · simp [(w098366 _).1 hy i (by omega)]

theorem w066778 (a : k) (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, w541206.w075639]

end w439130.w705092.Field

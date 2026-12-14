import P.M33989
set_option autoImplicit false
noncomputable section
namespace w258468.w329800.W
open IntermediateField Set w258468.W
open w803620 (w387038 w220459 w746031)
open w955610 (Over)
section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
def w381701 (A : Finset K) : Subalgebra k K where
  carrier := {a | w231743 k A a}
  mul_mem' := fun a b O o m => O.mul_mem _ _ (a O o m) (b O o m)
  add_mem' := fun a b O o m => O.add_mem _ _ (a O o m) (b O o m)
  algebraMap_mem' := fun c _ o _ => o c
variable {k}
theorem w095182 {A : Finset K} {b : K} (h : b ∈ A) : w231743 k A b := fun _ _ m => m b h
theorem w881329 {A : Finset K} {x : K} (h : IsIntegral (w381701 k A) x) : w231743 k A x := fun O o m => by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap (w381701 k A) K).codRestrict O fun r => r.2 O o m) (RingHom.id K) rfl)
  exact y.2
theorem w911543 {σ : Type} {A : Finset K} {h : σ → K} (tb : IsTranscendenceBasis k h) (m : ∀ i, h i ∈ A) : adjoin k (w381701 k A : Set K) = ⊤ := eq_top_iff.2 fun x _ => by
  obtain ⟨b, w277002, hb⟩ := ((tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := w381701 k A)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => w095182 (m i)))).exists_integral_multiple
  have w747348 : (b : K) ≠ 0 := fun e => w277002 (Subtype.ext e)
  have := div_mem (subset_adjoin k (w381701 k A : Set K) (w881329 hb)) (subset_adjoin k (w381701 k A : Set K) b.2)
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_left₀ _ w747348] at this
theorem w159780 {σ : Type} [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {u : σ → K} {i : σ} (h : w220459 k O u i) : Over k O := fun c => by
  rcases eq_or_ne c 0 with rfl | c0
  · rw [map_zero]; exact O.zero_mem
  · have := h.2.2 (MvPolynomial.C c) (MvPolynomial.C_ne_zero.2 c0) (by simp [MvPolynomial.vars_C])
    rw [MvPolynomial.aeval_C] at this
    exact (O.valuation_le_one_iff _).1 this.le
end

theorem w758666 (w342257 : w258468.W.w560818) (w457624 : w258468.W.w296086) (w676138 : w803620.w846000) : w258468.W.w300620 := by
  intro k K _ _ _ _ fg σ _ _ h D w357546 T A β ⟨⟨m1, w066881, w894543⟩, un, D', w605472, de⟩
  obtain rfl : D = D' := (w676138 k K fg σ h w357546.tb).1.unique w357546 w605472
  have w628036 : ∀ O, w563048 k σ A O → Over k O := fun O ⟨_, _, _, d, _⟩ => w159780 d
  have w374330 : ∀ O, w563048 k σ A O → ∀ i, ∀ a ∈ O, h i * D i a ∈ O := fun O pa i a ha =>
    (w457624 k K fg σ A O (h i • D i) pa).1 (w381701 k A) (fun b => w095182) (w911543 w357546.tb w894543) (fun a ha => ⟨ha O (w628036 O pa) pa.1, (de i).2 a ha⟩) a trivial ha
  have w553964 : ∀ O, w563048 k σ A O → O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c := fun O pa l i =>
    (w457624 k K fg σ A O (h i • D i) pa).2 β w066881 l (fun b hb => w374330 O pa i b (pa.1 b hb)) ((de i).1 O (w628036 O pa) pa.1)
  refine ⟨fun i τ hτ => w342257 k K fg σ h D w357546 A ⟨fun x => (w357546.tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := (adjoin k (A : Set K)).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin k (A : Set K) (w894543 i)))⟩ _ fun O pa => ?_,
    fun O pa => ⟨fun e => ⟨fun i => pa.1 _ (w894543 i), D, w357546, fun i a _ ha => ?_⟩, w553964 O pa⟩⟩
  · rw [← O.valuation_le_one_iff, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    rcases ((O.valuation_le_one_iff _).2 (pa.1 β m1)).eq_or_lt with e | l
    · have u := un O (w628036 O pa) pa.1 e τ (.inl hτ)
      rw [u]
      exact (O.valuation_le_one_iff _).2 (w374330 O pa i τ ((O.valuation_le_one_iff _).1 u.le))
    · exact w553964 O pa l i τ
  · have := (O.valuation_le_one_iff _).2 (w374330 O pa i a ha)
    rwa [map_mul, un O (w628036 O pa) pa.1 e _ (.inr ⟨i, rfl⟩), one_mul, O.valuation_le_one_iff] at this
end w258468.w329800.W

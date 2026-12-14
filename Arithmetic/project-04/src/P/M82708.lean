import P.M19154
set_option autoImplicit false

namespace w258468.w069090.V
open IntermediateField w955610 Submodule Set w803620
theorem v563462 (w499190 : w803620.w681056) {k Ω ι κ : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Fintype ι] [Fintype κ] (z : ι → Ω) (b : κ → Ω) (h : ∀ i, IsAlgebraic (adjoin k (range z)) (b i)) :
    ∃ d ≠ (0 : Ω), ∃ l, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (O : ValuationSubring L), Over k O →
      O.valuation (algebraMap Ω L d) * ht (algebraMap Ω L ∘ b) O ≤ ht (algebraMap Ω L ∘ z) O ^ l := by
  obtain ⟨d, d0, l, H⟩ := w499190 k Ω ι κ z b h
  refine ⟨d, d0, l, fun L _ _ _ _ O o => ?_⟩
  generalize hf : algebraMap Ω L = f
  have e : (O.comap f).valuation.IsEquiv (O.valuation.comap f) := Valuation.isEquiv_iff_val_le_one.2 (((O.comap f).valuation_le_one_iff _).trans (O.valuation_le_one_iff _).symm)
  have H := H (O.comap f) fun c => ValuationSubring.mem_comap.2 (by rw [← hf, ← IsScalarTower.algebraMap_apply]; exact o c)
  obtain ⟨β, m, -, eβ⟩ := w549013 (b := z) (O := O.comap f)
  obtain ⟨a, m', -, w986238⟩ := w549013 (b := f ∘ b) (O := O)
  have u : ∀ a ∈ insert 1 (range b), O.valuation (f d) * O.valuation (f a) ≤ ht (f ∘ z) O ^ l := fun a p => by
    have q : (O.comap f).valuation (d * a) ≤ (O.comap f).valuation (β ^ l) := by
      rw [map_mul, map_pow, eβ]
      refine le_trans (mul_le_mul' le_rfl ?_) H
      rcases p with rfl | ⟨i, rfl⟩
      exacts [(map_one _).trans_le (w017923 _ _), w647261 _ _ i]
    have r := (e _ _).1 q
    rw [Valuation.comap_apply, Valuation.comap_apply, map_mul, map_mul, map_pow, map_pow] at r
    refine r.trans (pow_le_pow_left' ?_ l)
    rcases m with rfl | ⟨i, rfl⟩
    exacts [by rw [map_one, map_one]; exact w017923 _ _, w647261 (f ∘ z) O i]
  rw [← w986238]
  rcases m' with rfl | ⟨i, rfl⟩
  exacts [by simpa only [map_one] using u 1 (.inl rfl), u _ (.inr ⟨i, rfl⟩)]
theorem v392561 (w499190 : w803620.w681056) {k Ω R L τ κ I A : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Field L] [Algebra k Ω] [Algebra Ω R] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Finite A] {t : τ → Ω} {y : κ → R} {ι : I → R →ₐ[Ω] L} {w c l l' : ℕ} {b : Fin l → Ω} (z : Fin l' → Ω)
    (a : Algebra.IsAlgebraic (adjoin k (range z)) Ω) {g : A → L} (h : ∀ J, w767388 k t y ι w c b (g J)) :
    ∃ (U : Submodule k L) (c' : ℕ), U.FG ∧ span Ω U = span Ω (range g) ∧ ∀ f ∈ U, w767388 k t y ι w c' z f := by
  obtain ⟨d, d0, e, H⟩ := v563462 (k := k) w499190 z b fun i => a.isAlgebraic _
  refine ⟨span k (range fun J => d ^ c • g J), e * c, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (le_antisymm (span_le.2 (range_subset_iff.2 fun J =>
    smul_mem _ _ (subset_span ⟨J, rfl⟩))) (span_le.2 (range_subset_iff.2 fun J => ?_))), fun f q => w228733.1 (span_le.2 (range_subset_iff.2 fun J => w228733.2 fun D w357546 O o => ?_) q)⟩
  · rw [← inv_smul_smul₀ (pow_ne_zero c d0) (g J)]
    exact smul_mem _ _ (subset_span ⟨J, rfl⟩)
  · rw [Algebra.smul_def]
    refine (h J D w357546 O o).smul ?_
    rw [map_pow, map_pow, ← mul_pow]
    exact (pow_le_pow_left' (H L O o.2) c).trans_eq (pow_mul _ _ _).symm
end w258468.w069090.V

import Mathlib
set_option autoImplicit false
noncomputable section
namespace w258468.w949994.W
open MvPolynomial Set Module

theorem box {R S τ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype τ] [DecidableEq τ] (w : τ → S) (e : ℕ)
    (h : ∀ A : MvPolynomial τ R, A.totalDegree ≤ Fintype.card τ * e → aeval w A = 0 → A = 0) : LinearIndependent R fun α : τ → Fin (e + 1) => ∏ i, w i ^ (α i : ℕ) := by
  let f : (τ → Fin (e + 1)) → τ →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)
  have w379032 : f.Injective := fun α β q => funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective q) i)
  refine Fintype.linearIndependent_iff.2 fun g z α => ?_
  have := h (∑ α, monomial (f α) (g α)) (totalDegree_finsetSum_le fun α _ => (totalDegree_monomial_le _ _).trans ?_) ?_
  · simpa [coeff_sum, coeff_monomial, w379032.eq_iff] using congrArg (·.coeff (f α)) this
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact Finset.sum_le_card_nsmul _ _ e fun i _ => Nat.lt_succ_iff.1 (α i).2
  · rw [map_sum, ← z]
    exact Finset.sum_congr rfl fun α _ => by rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Algebra.smul_def]; rfl

theorem up {R S K : Type} [CommRing R] [CommRing S] [CommRing K] [Algebra R K] [Algebra S K] {A : Subalgebra R K} {B : Subalgebra S K} (h : ∀ a ∈ A, a ∈ B) {y : K}
    (a : IsAlgebraic A y) : IsAlgebraic B y :=
  a.ringHom_of_comp_eq (Subring.inclusion (S := A.toSubring) (T := B.toSubring) h) (RingHom.id K) (Subring.inclusion_injective _) rfl

theorem w361913 {k K α β : Type} [Field k] [Field K] [Algebra k K] [Fintype α] [Fintype β] {R : Subalgebra k K} {f : α → K} {g : β → K} (hf : LinearIndependent k f) (w971688 : ∀ a, f a ∈ R)
    (hg : LinearIndependent R g) {V : Submodule k K} (fg : V.FG) {c : K} (c0 : c ≠ 0) (m : ∀ a b, c * (f a * g b) ∈ V) : Fintype.card α * Fintype.card β ≤ finrank k V := by
  have w674330 : LinearIndependent k fun a => (⟨f a, w971688 a⟩ : R) := LinearIndependent.of_comp R.val.toLinearMap hf
  have w399631 : LinearIndependent k fun p : α × β => f p.1 * g p.2 := linearIndependent_smul w674330 hg
  have w514551 := w399631.map' (LinearMap.mulLeft k c) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ c0))
  have w532452 : LinearIndependent k fun p : α × β => (⟨c * (f p.1 * g p.2), m p.1 p.2⟩ : V) := LinearIndependent.of_comp V.subtype w514551
  have := Module.Finite.iff_fg.2 fg
  exact (Fintype.card_prod α β).ge.trans w532452.fintype_card_le_finrank

theorem v072991 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Finite ι] {n t : ℕ} (x : ι → K) (top : IntermediateField.adjoin k (range x) = ⊤) (w627172 : Algebra.trdeg k K = n)
    (l : Fin t → K) (dep : ¬ AlgebraicIndependent k l) : ∃ (R : Subalgebra k K) (m r : ℕ) (y : Fin m → K), (∀ i, l i ∈ R) ∧ (∀ i, y i ∈ range x) ∧ AlgebraicIndependent R y ∧
      r + m = n + 1 ∧ r ≤ t := by
  have a0 : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) K := IntermediateField.isAlgebraic_adjoin_iff_top.1 (by
    rw [top]
    exact ⟨fun y => isAlgebraic_algebraMap (⟨y, trivial⟩ : (⊤ : IntermediateField k K))⟩)
  obtain ⟨R, lR, hR⟩ : ∃ R : Subalgebra k K, (∀ i, l i ∈ R) ∧ ∀ S a, a ∈ Algebra.adjoin k (range l ∪ S) ↔ a ∈ Algebra.adjoin R S := ⟨Algebra.adjoin k (range l),
    fun i => Algebra.subset_adjoin ⟨i, rfl⟩, fun S a => by rw [Algebra.adjoin_union_eq_adjoin_adjoin, Subalgebra.mem_restrictScalars]⟩
  have a1 : Algebra.IsAlgebraic (Algebra.adjoin R (range x)) K := ⟨fun y => up (fun a h => (hR _ a).1 (Algebra.adjoin_mono subset_union_right h)) (a0.1 y)⟩
  obtain ⟨m, y, yx, hY⟩ : ∃ (m : ℕ) (y : Fin m → K), (∀ i, y i ∈ range x) ∧ IsTranscendenceBasis R y := by
    obtain ⟨Y, yx, hY⟩ := exists_isTranscendenceBasis_subset (R := R) (range x)
    have := ((finite_range x).subset yx).fintype
    exact ⟨_, _, fun i => yx (Subtype.property _), hY.comp_equiv (Fintype.equivFin Y).symm⟩
  have m1 : m ≤ n := by
    have := (hY.1.restrictScalars (R := k) (algebraMap k _).injective).cardinalMk_le_trdeg
    rw [w627172, Cardinal.mk_fin] at this
    exact_mod_cast this
  have w066881 : n + 1 - m ≤ t := not_lt.1 fun q => dep <| by
    have : Algebra.IsAlgebraic (Algebra.adjoin k (range (Sum.elim l y))) K := ⟨fun a => up (fun a h => by rwa [Sum.elim_range, hR]) (hY.isAlgebraic.1 a)⟩
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k (Sum.elim l y) (by
      rw [w627172, Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast (by omega))).1.comp Sum.inl Sum.inl_injective
  exact ⟨R, m, _, y, lR, yx, hY.1, by omega, w066881⟩

theorem v537254 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Finite ι] {n s t : ℕ} (x : ι → K) (top : IntermediateField.adjoin k (range x) = ⊤) (w627172 : Algebra.trdeg k K = n)
    (H : ∀ b > 0, ∃ (V : Submodule k K) (c : K), c ≠ 0 ∧ V.FG ∧ finrank k V ≤ (s * b) ^ n ∧ ∀ (τ : Type) [Fintype τ] (w : τ → K) (a : τ → ℕ),
      (∀ i, w i ∈ Submodule.span k (range x)) → ∑ i, a i ≤ b → c * ∏ i, w i ^ a i ∈ V) (l : Fin t → K) (hl : ∀ i, l i ∈ Submodule.span k (range x))
    (dep : ¬ AlgebraicIndependent k l) : ∃ A ≠ (0 : MvPolynomial (Fin t) k), A.totalDegree ≤ (n + 1) * ((s * (n + 1)) ^ n + 1) ∧ aeval l A = 0 := by
  classical
  obtain ⟨R, m, r, y, lR, yx, hY, hr⟩ := v072991 x top w627172 l dep
  obtain ⟨e, he⟩ : ∃ e, e = (s * (n + 1)) ^ n + 1 := ⟨_, rfl⟩
  rw [← he]
  by_contra N
  push Not at N
  have i0 := box (R := k) (l ∘ Fin.castLE hr.2) e fun A d z => by_contra fun w160042 =>
    N (rename (Fin.castLE hr.2) A) (fun q => w160042 (rename_injective _ (Fin.castLE_injective _) (q.trans (map_zero _).symm)))
      ((totalDegree_rename_le _ _).trans (d.trans (Nat.mul_le_mul_right _ (by rw [Fintype.card_fin]; omega)))) (by rwa [aeval_rename])
  obtain ⟨V, c, c0, fg, fr, mem⟩ := H ((n + 1) * e) (by rw [he]; positivity)
  have := (w361913 i0 (fun _ => prod_mem fun i _ => pow_mem (lR _) _) (box y e fun A _ z => hY.eq_zero_of_aeval_eq_zero A z) fg c0 fun p q => by
    have := mem (Fin r ⊕ Fin m) (Sum.elim (l ∘ Fin.castLE hr.2) y) (Sum.elim (fun i => p i) fun i => q i)
      (Sum.rec (fun i => hl _) fun i => Submodule.subset_span (yx i)) ((Finset.sum_le_card_nsmul _ _ e fun i _ => by
        rcases i with i | i
        exacts [Nat.lt_succ_iff.1 (p i).2, Nat.lt_succ_iff.1 (q i).2]).trans_eq (by simp [hr.1]))
    rwa [Fintype.prod_sum_type] at this).trans fr
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, ← pow_add, hr.1] at this
  rw [← mul_assoc, mul_pow, pow_succ'] at this
  exact absurd this (not_le.2 (Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left e.le_succ n) (by positivity)))

end w258468.w949994.W

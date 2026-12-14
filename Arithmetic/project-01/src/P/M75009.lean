import Mathlib
set_option autoImplicit false

namespace w675311.K.w428008
open Set IntermediateField
variable {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ} (η : Fin r → Derivation k E E)
def w220534 : IntermediateField k E where
  carrier := {a | ∀ i, η i a = 0}
  mul_mem' a b i := by simp [a i, b i]
  add_mem' a b i := by simp [a i, b i]
  algebraMap_mem' c i := (η i).map_algebraMap c
  inv_mem' x a i := by simp [Derivation.leibniz_inv, a i]
def w685942 (i : Fin r) : Derivation (w220534 η) E E := Derivation.mk'
  { toFun := η i, map_add' := map_add _, map_smul' := fun c a => by simp [IntermediateField.smul_def, c.2 i] } (η i).leibniz
theorem v616128 {J : Type} [Fintype J] (b : J → E) (n : ℕ) : ∀ a : J → E, a ≠ 0 → (Function.support a).ncard ≤ n → (∀ w : List (Fin r), ∑ j, a j * w.foldr (fun i f => η i f) (b j) = 0) →
    ¬ LinearIndependent (w220534 η) b := by
  induction n with
  | zero => exact fun a a0 l _ => absurd (Function.support_eq_empty_iff.1 ((ncard_eq_zero).1 (Nat.le_zero.1 l))) a0
  | succ n ih =>
    intro a a0 l h
    obtain ⟨j, u⟩ := Function.ne_iff.1 a0
    replace h : ∀ w : List (Fin r), ∑ s, a s / a j * w.foldr (fun i f => η i f) (b s) = 0 := fun w => by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, h, zero_div]
    by_cases c : ∀ i, (fun s => η i (a s / a j)) = 0
    · exact fun y => div_ne_zero u u (congrArg Subtype.val (Fintype.linearIndependent_iff.1 y (fun s => ⟨a s / a j, fun i => congrFun (c i) s⟩) (h []) j))
    obtain ⟨i, c⟩ := not_forall.1 c
    refine ih _ c (Nat.le_of_lt_succ (lt_of_lt_of_le (ncard_lt_ncard (t := Function.support a) ⟨fun s y z => y (by simp [z]), fun y => y u (by simp [div_self u])⟩) l)) fun w => ?_
    simpa [Finset.sum_add_distrib, h (i :: w), show ∑ s, a s / a j * η i (w.foldr (fun i f => η i f) (b s)) = 0 from h (i :: w), mul_comm] using congrArg (η i) (h w)
theorem v454453 {K σ : Type} [Field K] [Algebra K E] [Fintype σ] {u : σ → E} (a : AlgebraicIndependent K u) : LinearIndependent K fun α : σ →₀ ℕ => ∏ i, u i ^ α i := by
  convert (MvPolynomial.basisMonomials σ K).linearIndependent.map' (MvPolynomial.aeval u).toLinearMap (LinearMap.ker_eq_bot.2 a) using 1
  ext α
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
theorem w537118 {K J : Type} [Field K] [Algebra K E] [Fintype J] (c : J → E) (δ : J → Derivation K E E) (x : E) : (∑ i, c i • δ i) x = ∑ i, c i * δ i x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := K) (A := E) (M := E)) (fun i => c i • δ i) _) x).trans (Finset.sum_apply _ _ _)
theorem flat {u : Fin (r + 1) → E} {P : MvPolynomial (Fin (r + 1)) E} (n : P ≠ 0)
    (h : ∀ w : List (Fin r), ∑ α : P.support, P.coeff α * w.foldr (fun i f => η i f) (∏ i, u i ^ α.1 i) = 0) : ¬ AlgebraicIndependent (w220534 η) u := fun a => by
  obtain ⟨α, m⟩ := MvPolynomial.support_nonempty.2 n
  exact v616128 η _ _ (fun α : P.support => P.coeff α) (Function.ne_iff.2 ⟨⟨α, m⟩, MvPolynomial.mem_support_iff.1 m⟩) le_rfl h ((v454453 a).comp _ Subtype.val_injective)
theorem v072991 {n : ℕ} {z : Fin n → E} (t : IsTranscendenceBasis k z) (l : LinearIndependent E η) (h : ∀ f : Fin (r + 1) → Fin n, ¬ AlgebraicIndependent (w220534 η) (z ∘ f))
    (d : ∀ (S : Set E) (y : E), IsAlgebraic (adjoin (w220534 η) S) y → ∀ D : Derivation (w220534 η) E E, (∀ s ∈ S, D s = 0) → D y = 0) : ∃ y : Fin r → E, IsTranscendenceBasis (w220534 η) y := by
  have := t.isAlgebraic
  have : Algebra.IsAlgebraic (Algebra.adjoin (w220534 η) (range z)) E := ⟨fun x => by
    have l : Algebra.adjoin k (range z) ≤ (Algebra.adjoin (w220534 η) (range z)).restrictScalars k := Algebra.adjoin_le Algebra.subset_adjoin
    exact (this.isAlgebraic x).ringHom_of_comp_eq (Subalgebra.inclusion l).toRingHom (RingHom.id E) (Subalgebra.inclusion_injective l) rfl⟩
  obtain ⟨s, s1, s2⟩ := exists_isTranscendenceBasis_subset (R := w220534 η) (range z)
  have := ((finite_range z).subset s1).fintype
  refine ⟨_, s2.comp_equiv (Fintype.equivFinOfCardEq (le_antisymm (not_lt.1 fun c => ?_) ?_)).symm⟩
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin (r + 1)).trans_le c)
    choose f hf using fun i => s1 (e i).2
    exact h f ((funext hf : z ∘ f = Subtype.val ∘ e) ▸ s2.1.comp e e.injective)
  have : LinearIndependent E fun i (x : s) => η i x := Fintype.linearIndependent_iff.2 fun c e => Fintype.linearIndependent_iff.1 l c (Derivation.ext fun x =>
    ((w537118 c η x).trans (w537118 c (w685942 η) x).symm).trans (d _ x (s2.isAlgebraic_field.isAlgebraic x) _ (forall_mem_range.2 fun y => (w537118 c (w685942 η) y).trans ((Finset.sum_apply _ _ _).symm.trans (congrFun e y)))))
  simpa using this.fintype_card_le_finrank
section
variable (k E) (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra Ω E] [IsScalarTower k Ω E] [Algebra.EssFiniteType k E]
omit [Algebra.EssFiniteType k E] in
theorem v777704 {σ ι : Type} {y : σ → E} (b : AlgebraicIndependent Ω y) {a : ι → Ω} (l : LinearIndependent k a) : LinearIndependent (Algebra.adjoin k (range y)) (algebraMap Ω E ∘ a) :=
  linearIndependent_iff'.2 fun T g e i m => by
    choose P hP using fun i => (Algebra.adjoin_range_eq_range_aeval k y).le (g i).2
    replace hP : ∀ i, MvPolynomial.aeval y (P i) = g i := hP
    have z := b.eq_zero_of_aeval_eq_zero (∑ i ∈ T, MvPolynomial.C (a i) * (P i).map (algebraMap k Ω)) (by
      simp only [map_sum, map_mul, MvPolynomial.aeval_map_algebraMap, hP, MvPolynomial.aeval_C, mul_comm (algebraMap Ω E _)]
      exact e)
    have : P i = 0 := MvPolynomial.ext _ _ fun α => linearIndependent_iff'.1 l T (fun i => (P i).coeff α) (by
      have := congrArg (fun Q : MvPolynomial σ Ω => Q.coeff α) z
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm (a _), ← Algebra.smul_def] at this
      exact this) i m
    exact Subtype.ext ((hP i).symm.trans (by rw [this, map_zero]; rfl))
include E in
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem fin [Algebra.IsAlgebraic k Ω] : FiniteDimensional k Ω := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis k E
  generalize (Subtype.val : s → E) = y at b
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType (adjoin k (range y)) E := .of_comp k _ E
  have : FiniteDimensional (adjoin k (range y)) E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have a := Module.Basis.ofVectorSpace k Ω
  have : LinearIndependent (adjoin k (range y)) (algebraMap Ω E ∘ a) := (LinearIndependent.iff_fractionRing (Algebra.adjoin k (range y)) _).1
    (v777704 k E Ω (b.1.extendScalars Ω) a.linearIndependent)
  have := this.finite
  exact .of_basis a
variable {k E}
theorem v121055 {n : ℕ} {z : Fin n → E} (t : IsTranscendenceBasis k z) : Algebra.EssFiniteType k Ω := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis k Ω
  have : Finite s := Cardinal.lt_aleph0_iff_finite.1 ((b.1.map' (f := IsScalarTower.toAlgHom k Ω E) (algebraMap Ω E).injective).cardinalMk_le_trdeg.trans_lt
    (t.cardinalMk_eq_trdeg ▸ Cardinal.lt_aleph0_of_finite _))
  generalize (Subtype.val : s → Ω) = y at b
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType (adjoin k (range y)) E := .of_comp k _ E
  have := fin (adjoin k (range y)) E Ω
  have : Algebra.EssFiniteType k (adjoin k (range y)) := essFiniteType_iff.2 (fg_adjoin_of_finite (finite_range y))
  exact .comp k (adjoin k (range y)) Ω
end

end w675311.K.w428008

import Mathlib
set_option autoImplicit false

namespace w675311.w431496
open MvPolynomial

theorem up {L L' : Type} [Field L] [Field L'] (χ : L →+* L') (O : ValuationSubring L) : ∃ O' : ValuationSubring L', O'.comap χ = O := by
  obtain ⟨O', h, lo⟩ := IsLocalRing.exists_factor_valuationRing (χ.comp O.subtype)
  refine ⟨O', SetLike.ext fun x => ⟨fun m => by_contra fun n => ?_, fun m => h ⟨x, m⟩⟩⟩
  have x0 : x ≠ 0 := fun z => n (z ▸ zero_mem O)
  obtain ⟨y, e⟩ := (lo.map_nonunit ⟨x⁻¹, (O.mem_or_inv_mem x).resolve_left n⟩ (IsUnit.of_mul_eq_one ⟨χ x, m⟩
    (Subtype.ext ((map_mul χ _ _).symm.trans (by rw [show O.subtype ⟨x⁻¹, _⟩ = x⁻¹ from rfl, inv_mul_cancel₀ x0, map_one]; rfl))))).exists_right_inv
  have e' : x⁻¹ * y = 1 := congrArg Subtype.val e
  exact n ((inv_mul_eq_one₀ x0).1 e' ▸ y.2)

variable {A L σ J : Type} [CommRing A] [Field L]

theorem v759039 (O : ValuationSubring L) {x y z : L} (e : x = y * z) (m : z ∈ O) : O.valuation x ≤ O.valuation y := by
  rw [e, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff z).2 m)

theorem small {f : A →+* L} {O : ValuationSubring L} (hf : ∀ a, f a ∈ O) {x : σ → L} (hx : ∀ i, x i ∈ O) {G : J → MvPolynomial σ A}
    {r : O.ValueGroup} (w575353 : 0 < r) (h : ∀ j, O.valuation (eval₂ f x (G j)) < r) {g : MvPolynomial σ A} (m : g ∈ Ideal.span (Set.range G)) :
    O.valuation (eval₂ f x g) < r := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨j, rfl⟩ := m; exact h j
  | zero => rwa [eval₂_zero, map_zero]
  | add p q _ _ a b => rw [eval₂_add]; exact Valuation.map_add_lt _ a b
  | smul c p _ a =>
    refine (v759039 O (z := eval₂ f x c) (by rw [smul_eq_mul, eval₂_mul, mul_comm]) ?_).trans_lt a
    induction c using MvPolynomial.induction_on with
    | C a => rw [eval₂_C]; exact hf a
    | add p q a b => rw [eval₂_add]; exact add_mem a b
    | mul_X p s a => rw [eval₂_mul, eval₂_X]; exact mul_mem a (hx s)

theorem den {A' : Type} [CommRing A'] [IsDomain A] [Algebra A L] [IsFractionRing A L] [Finite J] {j : A →+* A'} {e : A' →+* L} (i : Function.Injective e)
    (h : ∀ a, e (j a) = algebraMap A L a) (γ : J → MvPolynomial σ A') : ∃ v ≠ (0 : A), ∃ γ₀ : J → MvPolynomial σ A, ∀ t, map j (γ₀ t) = C (j v) * γ t := by
  obtain ⟨v, w573381⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun q : Σ t, (γ t).support => e ((γ q.1).coeff q.2)
  refine ⟨v, nonZeroDivisors.coe_ne_zero v, Classical.skolem.1 fun t => mem_range_map_iff_coeffs_subset.2 fun c m => ?_⟩
  obtain ⟨α, m', rfl⟩ := mem_coeffs_iff.1 m
  rw [mem_support_iff, coeff_C_mul] at m'
  obtain ⟨a, ha⟩ := w573381 ⟨t, α, mem_support_iff.2 (right_ne_zero_of_mul m')⟩
  exact ⟨a, i (by rw [h, ha, coeff_C_mul, map_mul, h, Algebra.smul_def])⟩

theorem v563462 [Fintype σ] [Algebra A L] {d : ℕ} {p : MvPolynomial σ A} (h : p.IsHomogeneous d) (c : L) (x : σ → L) :
    aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have : ∑ i, α i = d := by rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; exact h (mem_support_iff.1 m)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem w715738 {Ω : Type} [Field Ω] [IsDomain A] [Algebra A Ω] [Algebra.IsAlgebraic A Ω]
    (ex : ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k), ∃ ρ : integralClosure A Ω →+* k, ρ.comp (algebraMap A _) = φ) {N d : ℕ}
    {G : J → MvPolynomial (Fin N) A} (hG : ∀ j, (G j).IsHomogeneous d)
    (sp : ∀ l : Fin N → Ω, (∀ x, (∀ j, aeval x (G j) = 0) → ∑ i, l i * x i = 0) → l = 0) : ∃ t ≠ (0 : A), ∀ (L : Type) [Field L] (φ : A →+* L)
      (O : ValuationSubring L) (l : Fin N → L), φ t ≠ 0 → (∀ c, φ c ∈ O) → (∃ i, O.valuation (l i) = 1) → ∃ (L' : Type) (_ : Field L') (χ : L →+* L')
        (O' : ValuationSubring L') (x : Fin N → L'), O'.comap χ = O ∧ x ≠ 0 ∧ (∀ j, eval₂ (χ.comp φ) x (G j) = 0) ∧ (∀ i, x i ∈ O') ∧
          O'.valuation (χ (φ t)) ≤ O'.valuation (∑ i, χ (l i) * x i) := by
  classical
  have top : Submodule.span Ω {x : Fin N → Ω | ∀ j, aeval x (G j) = 0} = ⊤ := by
    by_contra h
    obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have := sp (fun i => f fun j => if i = j then 1 else 0) fun x hx => by
      have h1 : f x = 0 := hf (Submodule.subset_span hx)
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h1
    refine w085608 (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun i _ => smul_eq_zero.2 (.inr (congrFun this i))
  choose n c P e using fun i : Fin N => Submodule.mem_span_set'.1 (top.ge (Submodule.mem_top (x := fun j => if i = j then 1 else 0)))
  obtain ⟨t, t0, ht⟩ := Algebra.IsAlgebraic.exists_integral_multiples A
    (Finset.univ.image fun q : Σ i, Fin (n i) × Option (Fin N) => q.2.2.elim (c q.1 q.2.1) (P q.1 q.2.1).1)
  obtain ⟨z, hz⟩ : ∃ z : ∀ i, Fin (n i) → Option (Fin N) → integralClosure A Ω, ∀ i a o, (z i a o).1 = algebraMap A Ω t * o.elim (c i a) (P i a).1 :=
    ⟨fun i a o => ⟨_, ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, a, o⟩))⟩, fun _ _ _ => Algebra.smul_def _ _⟩
  have w617143 : ∀ i a j, aeval (fun m => z i a (some m)) (G j) = 0 := fun i a j => Subtype.ext
    ((comp_aeval_apply _ (integralClosure A Ω).val _).trans ((congrArg (aeval · (G j)) (funext fun m => hz i a (some m))).trans
      ((v563462 (hG j) _ (P i a).1).trans (mul_eq_zero_of_right _ ((P i a).2 j)))))
  have w020316 : ∀ i m, ∑ a, z i a none * z i a (some m) = if i = m then algebraMap A _ (t * t) else 0 := fun i m => Subtype.ext (by
    have := congrFun (e i) m
    rw [Finset.sum_apply] at this
    have q : ∑ a, (z i a none).1 * (z i a (some m)).1 = algebraMap A Ω (t * t) * if i = m then 1 else 0 := by
      rw [← this, Finset.mul_sum, map_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [hz, hz]; exact mul_mul_mul_comm _ _ _ _
    refine (map_sum (integralClosure A Ω).val _ _).trans (q.trans ?_)
    split_ifs
    exacts [mul_one _, mul_zero _])
  refine ⟨t * t, mul_ne_zero t0 t0, fun L _ φ O l h0 hφ ⟨i, li⟩ => ?_⟩
  obtain ⟨L', _, _, ⟨χ⟩⟩ : ∃ (L' : Type) (_ : Field L'), IsAlgClosed L' ∧ Nonempty (L →+* L') :=
    ⟨AlgebraicClosure L, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  obtain ⟨O', rfl⟩ := up χ O
  obtain ⟨ρ, hρ⟩ := ex L' (χ.comp φ)
  have hm : ∀ y, ρ y ∈ O' := fun y => by
    obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq (T := O') ((χ.comp φ).codRestrict O' hφ) ρ hρ.symm
      (Algebra.IsIntegral.isIntegral y))
    exact e ▸ w.2
  have v0 : O'.valuation (χ (φ (t * t))) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero χ).2 h0)
  obtain ⟨a, ha⟩ : ∃ a, O'.valuation (χ (φ (t * t))) ≤ O'.valuation (∑ m, χ (l m) * ρ (z i a (some m))) := by
    by_contra! h
    have w702372 : l i ≠ 0 := fun z => zero_ne_one ((map_zero _).symm.trans (z ▸ li))
    have q : ∑ a, (∑ m, χ (l m) * ρ (z i a (some m))) * ρ (z i a none) = χ (l i) * χ (φ (t * t)) := by
      simp only [Finset.sum_mul, mul_assoc (χ _), ← map_mul ρ, mul_comm _ (z i _ none)]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← map_sum ρ, w020316, apply_ite ρ, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact congrArg _ (RingHom.congr_fun hρ _)
    refine (Valuation.map_sum_lt _ v0 fun a (_ : a ∈ Finset.univ) => (v759039 O' rfl (hm (z i a none))).trans_lt (h a)).not_ge
      (v759039 O' (z := χ (l i)⁻¹) ?_ (((O'.comap χ).valuation_le_one_iff _).1 (by rw [map_inv₀, li, inv_one])))
    rw [q, mul_right_comm, ← map_mul, mul_inv_cancel₀ w702372, map_one, one_mul]
  refine ⟨L', inferInstance, χ, O', _, rfl, fun z => v0 (le_zero_iff.1 (ha.trans_eq ?_)), fun j => ?_, fun m => hm _, ha⟩
  · rw [Finset.sum_eq_zero fun m _ => mul_eq_zero_of_right _ (congrFun z m), map_zero]
  · rw [← hρ]
    exact (eval₂_comp_left ρ _ _ _).symm.trans ((congrArg ρ (w617143 i a j)).trans (map_zero ρ))

end w675311.w431496

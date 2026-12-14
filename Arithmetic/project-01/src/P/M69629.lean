import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w417437
open MvPolynomial Filter

theorem wt {σ K : Type} [Field K] (π : σ → ℕ) (u : ℕ → K) (m : σ →₀ ℕ) :
    ((Finsupp.weight (fun v => (Finsupp.single (π v) 1 : ℕ →₀ ℕ)) m).prod fun a e => u a ^ e) = m.prod fun v e => u (π v) ^ e := by
  induction m using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.prod_zero_index, Finsupp.prod_zero_index]
  | add f g hf hg =>
    rw [map_add, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), hf, hg]
  | single v e =>
    rw [Finsupp.weight_apply, Finsupp.sum_single_index, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.prod_single_index, Finsupp.prod_single_index] <;> simp

theorem v081207 {σ k K : Type} [Field k] [Field K] (π : σ → ℕ) (f : k →+* K) (t : σ → K) (u : ℕ → K) {P : MvPolynomial σ k}
    {d : ℕ →₀ ℕ} (h : P.IsWeightedHomogeneous (fun v => Finsupp.single (π v) 1) d) :
    eval₂ f (fun v => t v * u (π v)) P = (d.prod fun a e => u a ^ e) * eval₂ f t P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← h (mem_support_iff.1 hm), wt]
  simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.prod]
  ring

theorem v485645 {k K : Type} [Field k] [Field K] {n : ℕ → ℕ} (ψ : MvPolynomial (Σ a, Fin (n a)) k →+* K)
    (O : ValuationSubring K) (φ : k →+* O) (ξ : O →+* k) (h1 : ∀ c, (φ c : K) = ψ (C c)) (h2 : ∀ c, ξ (φ c) = c)
    (h : ∀ a, ∃ i, ψ (X ⟨a, i⟩) ≠ 0) : ∃ T : (Σ a, Fin (n a)) → k, (∀ a, ∃ i, T ⟨a, i⟩ ≠ 0) ∧
      ∀ (P : MvPolynomial (Σ a, Fin (n a)) k) (d : ℕ →₀ ℕ), P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
        ψ P = 0 → eval T P = 0 := by
  have w382937 : ∀ a, ∃ j : Fin (n a), ψ (X ⟨a, j⟩) ≠ 0 ∧ ∀ i, ψ (X ⟨a, i⟩) * (ψ (X ⟨a, j⟩))⁻¹ ∈ O := fun a => by
    obtain ⟨i₀, h₀⟩ := h a
    have : Nonempty (Fin (n a)) := ⟨i₀⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun i : Fin (n a) => O.valuation (ψ (X ⟨a, i⟩))
    refine ⟨j, fun z => h₀ ?_, fun i => (O.valuation_le_one_iff _).1 ?_⟩
    · have := hj i₀
      rw [z, map_zero, le_zero_iff] at this
      exact (map_eq_zero O.valuation).1 this
    · rw [← div_eq_mul_inv, map_div₀]
      exact div_le_one_of_le₀ (hj i) zero_le
  choose j w271445 w874362 using w382937
  let s : (Σ a, Fin (n a)) → O := fun v => ⟨ψ (X v) * (ψ (X ⟨v.1, j v.1⟩))⁻¹, w874362 v.1 v.2⟩
  refine ⟨ξ ∘ s, fun a => ⟨j a, ?_⟩, fun P d hP z => ?_⟩
  · have : s ⟨a, j a⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (w271445 a))
    rw [Function.comp_apply, this, map_one]
    exact one_ne_zero
  · have e1 : O.subtype.comp φ = ψ.comp C := RingHom.ext h1
    have e2 : ξ.comp φ = RingHom.id k := RingHom.ext h2
    have w694113 : eval₂ (ψ.comp C) (ψ ∘ X) P = 0 := by rw [← eval₂_comp_left, eval₂_eta, z]
    have w033666 : O.subtype (eval₂ φ s P) = 0 := by
      rw [eval₂_comp_left, e1]
      have := v081207 (fun v : (Σ a, Fin (n a)) => v.1) (ψ.comp C) (ψ ∘ X) (fun a => (ψ (X ⟨a, j a⟩))⁻¹) hP
      rw [w694113, mul_zero] at this
      exact this
    have w574061 : eval₂ φ s P = 0 := Subtype.ext w033666
    have w727708 := eval₂_comp_left ξ φ s P
    rw [w574061, map_zero, e2] at w727708
    exact w727708.symm

section
variable {σ k : Type} [Field k] (V : ℕ → ValuationSubring k) (U : Ultrafilter ℕ) (T : ℕ → σ → k)

theorem w047497 (hm : ∀ c, ∀ᶠ p in U, c ∈ V p) (hT : ∀ v, ∀ᶠ p in U, T p v ∈ V p) (P : MvPolynomial σ k) :
    ∀ᶠ p in U, eval (T p) P ∈ V p := by
  induction P using MvPolynomial.induction_on with
  | C a => exact (hm a).mono fun p h => by rwa [eval_C]
  | add p q hp hq => exact (hp.and hq).mono fun _ h => by rw [map_add]; exact add_mem h.1 h.2
  | mul_X p i hp => exact (hp.and (hT i)).mono fun _ h => by rw [map_mul, eval_X]; exact mul_mem h.1 h.2

theorem v113605 (hm : ∀ c, ∀ᶠ p in U, c ∈ V p) (hT : ∀ v, ∀ᶠ p in U, T p v ∈ V p) : ∃ I : Ideal (MvPolynomial σ k), I.IsPrime ∧
    ∀ P, P ∈ I ↔ ∀ᶠ p in U, (V p).valuation (eval (T p) P) < 1 := by
  let I : Ideal (MvPolynomial σ k) :=
    { carrier := {P | ∀ᶠ p in U, (V p).valuation (eval (T p) P) < 1}
      add_mem' := fun {a b} ha hb => (Eventually.and ha hb).mono fun p h => by
        rw [map_add]
        exact (V p).valuation.map_add_lt h.1 h.2
      zero_mem' := Eventually.of_forall fun p => by
        rw [map_zero, map_zero]
        exact zero_lt_one
      smul_mem' := fun c a ha => ((w047497 V U T hm hT c).and ha).mono fun p h => by
        rw [smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left' (((V p).valuation_le_one_iff _).2 h.1)).trans_lt h.2 }
  have hI : ∀ P, P ∈ I ↔ ∀ᶠ p in U, (V p).valuation (eval (T p) P) < 1 := fun _ => Iff.rfl
  refine ⟨I, ⟨fun e => ?_, fun {a b} h => ?_⟩, hI⟩
  · obtain ⟨p, hp⟩ := ((hI 1).1 (e ▸ Submodule.mem_top)).exists
    rw [map_one, map_one] at hp
    exact lt_irrefl _ hp
  · rw [hI, hI, ← Ultrafilter.eventually_or]
    refine ((hI _).1 h).mono fun p hp => ?_
    rw [map_mul, map_mul] at hp
    by_contra g
    obtain ⟨g1, g2⟩ := not_or.1 g
    have := mul_le_mul' (not_lt.1 g1) (not_lt.1 g2)
    rw [one_mul] at this
    exact not_lt.2 this hp
end

theorem split {σ k Ω M : Type} [Field k] [Field Ω] [Algebra k Ω] [AddCommMonoid M] (w : σ → M) (d : M) (P : MvPolynomial σ Ω)
    (h : P.IsWeightedHomogeneous w d) : ∃ (r : ℕ) (g : Fin r → Ω) (Q : Fin r → MvPolynomial σ k), LinearIndependent k g ∧
      (∀ i, (Q i).IsWeightedHomogeneous w d) ∧ ∀ x : σ → k, eval (algebraMap k Ω ∘ x) P = ∑ i, eval x (Q i) • g i := by
  classical
  let N : Submodule k Ω := Submodule.span k (↑(P.support.image fun m => P.coeff m) : Set Ω)
  have : FiniteDimensional k N := FiniteDimensional.span_finset k _
  let b := Module.finBasis k N
  have hc : ∀ m, ∃ c : Fin (Module.finrank k N) → k, m ∈ P.support → P.coeff m = ∑ i, c i • (N.subtype ∘ b) i := fun m => by
    by_cases hm : m ∈ P.support
    · have mem : P.coeff m ∈ N := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hm))
      refine ⟨fun i => b.repr ⟨_, mem⟩ i, fun _ => ?_⟩
      have := congrArg N.subtype (b.sum_repr ⟨_, mem⟩)
      rw [map_sum] at this
      exact this.symm
    · exact ⟨0, fun a => absurd a hm⟩
  choose c hc using hc
  refine ⟨_, N.subtype ∘ b, fun i => ∑ m ∈ P.support, monomial m (c m i), b.linearIndependent.map' _ N.ker_subtype,
    fun i => IsWeightedHomogeneous.sum _ _ _ fun m hm => isWeightedHomogeneous_monomial w m _ (h (mem_support_iff.1 hm)),
    fun x => ?_⟩
  generalize N.subtype ∘ b = g at hc ⊢
  rw [eval_eq]
  simp only [map_sum, eval_monomial, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hc m hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def, Finsupp.prod, map_mul, map_prod, map_pow, Function.comp_apply]
  ring

end w803620.w417437

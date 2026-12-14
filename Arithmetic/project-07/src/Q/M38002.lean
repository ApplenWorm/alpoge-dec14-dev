module
public import Q.M18194

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace w107842

theorem w251190 {σ k : Type*} [Field k] (u : σ → ℕ) (τ : k[X]) (G : MvPolynomial σ k[X])
    (L : k[X] →ₗ[k] k) (ξ : σ → k) :
    L (eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) =
      eval ξ (∑ I ∈ G.support, monomial I (L (G.coeff I * τ ^ Finsupp.weight u I))) := by
  rw [eval_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [eval_monomial]
  have h1 : (∏ v ∈ I.support, (τ ^ u v * Polynomial.C (ξ v)) ^ I v) =
      Polynomial.C (I.prod fun v e => ξ v ^ e) * τ ^ Finsupp.weight u I := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.prod, map_prod, Polynomial.C_pow,
      ← pow_mul, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    rw [mul_comm]
    congr 2
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [h1, ← mul_assoc, mul_comm (G.coeff I), mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul, mul_comm]

def w672367 {k : Type*} [Field k] (a : k) (x : ℤ) : AddSubgroup (RatFunc k) where
  carrier := {c | ∃ f g : k[X], g.eval a ≠ 0 ∧
    c * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ x *
      algebraMap k[X] (RatFunc k) g = algebraMap k[X] (RatFunc k) f}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  add_mem' := by
    rintro c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * g' + f' * g, g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    simp only [map_add, map_mul]
    linear_combination (algebraMap k[X] (RatFunc k) g') * h1 + (algebraMap k[X] (RatFunc k) g) * h2
  neg_mem' := by
    rintro c ⟨f, g, hg, h⟩
    refine ⟨-f, g, hg, ?_⟩
    simp only [map_neg]
    linear_combination -h

theorem w087482 {k : Type*} [Field k] (a : k) :
    algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (Polynomial.X_sub_C_ne_zero a)

def w513031 {k : Type*} [Field k] (a : k) : w560912 (RatFunc k) where
  F := w672367 a
  one := ⟨1, 1, by simp, by simp⟩
  mul := by
    rintro x y c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * f', g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    rw [zpow_add₀ (w087482 a)]
    simp only [map_mul]
    linear_combination (d * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ y *
      algebraMap k[X] (RatFunc k) g') * h1 + algebraMap k[X] (RatFunc k) f * h2

end w107842

def w560912.U {K : Type*} [Field K] (Φ : w560912 K) (c : K) : Prop := c ≠ 0 ∧ c ∈ Φ.F 0 ∧ c⁻¹ ∈ Φ.F 0

structure Loc {K : Type*} [Field K] (Φ : w560912 K) (τ : K) : Prop where
  mono : Monotone Φ.F
  ne : τ ≠ 0
  mem : τ ∈ Φ.F (-1)
  inv : τ⁻¹ ∈ Φ.F 1
  loc : ∀ c d, Φ.U c → d ∈ Φ.F (-1) → Φ.U (c + d)

theorem w724722 {k : Type*} [Field k] (a : k) : ∃ Φ : w560912 (RatFunc k),
    Loc Φ (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a)) ∧
    (∀ f : k[X], algebraMap k[X] (RatFunc k) f ∈ Φ.F 0) ∧
    (∀ f : k[X], f.eval a ≠ 0 → Φ.U (algebraMap k[X] (RatFunc k) f)) ∧
    ∀ (f : k[X]) (M : ℕ), algebraMap k[X] (RatFunc k) f ∈ Φ.F (-(M : ℤ)) →
      (Polynomial.X - Polynomial.C a) ^ M ∣ f := by
  classical
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := RatFunc.algebraMap_injective k
  have hτ : (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) ≠ 0 := w107842.w087482 a
  refine ⟨w107842.w513031 a, ⟨?_, hτ, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy c hc
    obtain ⟨f, g, hg, h⟩ := hc
    obtain ⟨m, rfl⟩ := Int.le.dest hxy
    refine ⟨f * (Polynomial.X - Polynomial.C a) ^ m, g, hg, ?_⟩
    rw [zpow_add₀ hτ, zpow_natCast, map_mul, map_pow]
    linear_combination ((algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a)) ^ m * h
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_neg_one, mul_inv_cancel₀ hτ]; simp
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_one, inv_mul_cancel₀ hτ]; simp
  · rintro c d ⟨hc0, ⟨f, g, hg, h1⟩, ⟨f', g', hg', h2⟩⟩ ⟨f'', g'', w988809, h3⟩
    simp only [zpow_zero, mul_one] at h1 h2
    rw [zpow_neg_one] at h3
    have hff : f * f' = g * g' := by
      apply hinj
      rw [map_mul, map_mul, ← h1, ← h2]
      field_simp
    have w741467 : f.eval a ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval a) hff
      rw [Polynomial.eval_mul, Polynomial.eval_mul, h0, zero_mul] at this
      exact mul_ne_zero hg hg' this.symm
    set N := f * g'' + (Polynomial.X - Polynomial.C a) * f'' * g with hN
    have w984532 : N.eval a ≠ 0 := by
      simp only [hN, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      exact mul_ne_zero w741467 w988809
    have hsum : (c + d) * (algebraMap k[X] (RatFunc k)) (g * g'') = (algebraMap k[X] (RatFunc k)) N := by
      have w977972 : d * (algebraMap k[X] (RatFunc k)) g'' = (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) * (algebraMap k[X] (RatFunc k)) f'' := by
        rw [← h3]; field_simp
      simp only [hN, map_add, map_mul]
      linear_combination ((algebraMap k[X] (RatFunc k)) g'') * h1 + ((algebraMap k[X] (RatFunc k)) g) * w977972
    have hg0 : (algebraMap k[X] (RatFunc k)) (g * g'') ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => by
        have := congrArg (Polynomial.eval a) h0
        rw [Polynomial.eval_mul, Polynomial.eval_zero] at this
        exact mul_ne_zero hg w988809 this)
    have w595136 : (algebraMap k[X] (RatFunc k)) N ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => w984532 (by rw [h0, Polynomial.eval_zero]))
    have hcd : c + d ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsum; exact w595136 hsum.symm
    refine ⟨hcd, ⟨N, g * g'', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg w988809, ?_⟩,
      ⟨g * g'', N, w984532, ?_⟩⟩
    · rw [zpow_zero, mul_one, hsum]
    · rw [zpow_zero, mul_one, ← hsum]; field_simp
  · intro f; exact ⟨f, 1, by simp, by simp⟩
  · intro f hf
    have w029106 : (algebraMap k[X] (RatFunc k)) f ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => hf (by rw [h0, Polynomial.eval_zero]))
    exact ⟨w029106, ⟨f, 1, by simp, by simp⟩,
      ⟨1, f, hf, by rw [zpow_zero, mul_one, inv_mul_cancel₀ w029106, map_one]⟩⟩
  · rintro f M ⟨f1, g1, hg1, h⟩
    have hfg : f * g1 = (Polynomial.X - Polynomial.C a) ^ M * f1 := by
      apply hinj
      rw [map_mul, map_mul, map_pow, ← h, zpow_neg, zpow_natCast]
      field_simp
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a) g1 :=
      (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.2
        (fun hd => hg1 (Polynomial.dvd_iff_isRoot.1 hd))
    exact (hcop.pow_left).dvd_of_dvd_mul_right ⟨f1, hfg⟩

theorem w179378 {σ k : Type*} [Field k] [Infinite k] (u : σ → ℕ) {τ : k[X]} (hτ : τ ≠ 0)
    (G : MvPolynomial σ k[X]) (M : ℕ)
    (h : ∀ ξ : σ → k, τ ^ M ∣ eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) (I : σ →₀ ℕ) :
    τ ^ (M - Finsupp.weight u I) ∣ G.coeff I := by
  classical
  set J : Ideal k[X] := Ideal.span {τ ^ M}
  have key : τ ^ M ∣ G.coeff I * τ ^ Finsupp.weight u I := by
    have hmem : G.coeff I * τ ^ Finsupp.weight u I ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := (Module.forall_dual_apply_eq_zero_iff k
        (Ideal.Quotient.mkₐ k J (G.coeff I * τ ^ Finsupp.weight u I))).1
      apply this
      intro φ
      set L : k[X] →ₗ[k] k := φ ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap
      have hP : (∑ I ∈ G.support, monomial I (L (G.coeff I * τ ^ Finsupp.weight u I))) = 0 := by
        apply MvPolynomial.funext
        intro ξ
        rw [← w107842.w251190, map_zero]
        have hz : Ideal.Quotient.mkₐ k J (eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton.2 (h ξ)
        simp only [L, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hz,
          map_zero]
      have hc := w670675 I hP
      simp only [coeff_sum, v925346] at hc
      rw [Finset.sum_eq_single I (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun hI => by rw [coeff_monomial, if_pos rfl, notMem_support_iff.1 hI, zero_mul,
          map_zero]), coeff_monomial, if_pos rfl] at hc
      simpa [L] using hc
    exact Ideal.mem_span_singleton.1 hmem
  rcases le_total M (Finsupp.weight u I) with hle | hle
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd _
  · have : τ ^ M = τ ^ (M - Finsupp.weight u I) * τ ^ Finsupp.weight u I := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [this] at key
    exact (mul_dvd_mul_iff_right (pow_ne_zero _ hτ)).1 key

end w548559

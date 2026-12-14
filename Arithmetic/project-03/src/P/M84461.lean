module

public import P.M74252

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private lemma w931842 (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (x : w935068 g M ⊕ w935068 g M) :
    Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
      (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
        MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) := by
  cases x <;> rfl

private lemma w537890 (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (a : ℂ) :
    w256730 σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * ∏ x ∈ m.support, Sum.elim ε ε x ^ m x) := by
  rw [w256730, aeval_monomial]
  simp only [w931842, mul_pow, ← C_pow]
  rw [Finsupp.prod, Finset.prod_mul_distrib, ← map_prod, monomial_eq,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod, C_mul, algebraMap_eq]
  ring

private lemma w143102 {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : α →₀ ℕ}
    (hm : m ∈ S) : (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff (m.mapDomain f) = c m := by
  rw [coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, ite_eq_left_iff]
    exact fun h => absurd rfl h
  · intro n _ hn
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (Finsupp.mapDomain_injective hf h) hn
  · exact fun h => absurd hm h

private lemma w430407 {α β : Type*} [DecidableEq β] {f : α → β}
    (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : β →₀ ℕ}
    (hm : m ∉ S.image (Finsupp.mapDomain f)) :
    (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd (Finset.mem_image.2 ⟨n, hn, h⟩) hm

public theorem w037557 : w562561 := by
  intro g M hM hfin w895881 φ k hk hφ σ hσ P A v
  classical
  have hf : Function.Injective (Sum.map σ σ) :=
    Sum.map_injective.2 ⟨σ.injective, σ.injective⟩
  have hQ : w256730 σ (w566588 M k) (P.map (φ : ℂ →+* ℂ)) =
      ∑ m ∈ P.support, monomial (m.mapDomain (Sum.map σ σ))
        (φ (P.coeff m) *
          ∏ x ∈ m.support, Sum.elim (w566588 M k) (w566588 M k) x ^ m x) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, map_monomial, w537890]
    rfl
  unfold w855833
  rw [hQ, map_sum]
  rw [Finset.sum_subset (s₂ := P.support.image (Finsupp.mapDomain (Sum.map σ σ)))]
  · rw [Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [w143102 hf _ _ hm, map_mul,
      w895881 hfin φ k hk hφ σ hσ m A v, mul_assoc]
  · intro m hm
    by_contra h
    exact (mem_support_iff.1 hm) (w430407 _ _ h)
  · intro m _ hm
    rw [notMem_support_iff.1 hm, zero_mul]

end w439130.w611278

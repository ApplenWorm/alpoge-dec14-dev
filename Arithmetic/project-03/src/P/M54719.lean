module
public import P.M75717

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w498248 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  have e : ∀ r : MvPolynomial σ ℤ, r.support ⊆ p.support ∪ q.support →
      ∑ a ∈ r.support, (r.coeff a).natAbs = ∑ a ∈ p.support ∪ q.support, (r.coeff a).natAbs := by
    intro r hr
    refine Finset.sum_subset hr fun a _ ha => ?_
    rw [notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [e _ support_add, e p Finset.subset_union_left, e q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem w801087 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w498248 _ _).trans (Nat.add_le_add_left ih _)

private theorem w655955 {η : Type} (σ : w935068 g 2 → w935068 g M) :
    (w440527 σ : MvPolynomial (w935068 g M ⊕ η) ℤ) =
      monomial (∑ s, Finsupp.single (Sum.inl (σ s)) 1) 1 := by
  rw [monomial_sum_one]
  rfl

private theorem w870290 : card (w935068 g 2) = 4 ^ g := by
  simp only [w935068, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem w399502 {η : Type} {b : ℕ} (n : (w935068 g 2 → w935068 g M) → ℤ)
    (hn : ∀ σ, (n σ).natAbs ≤ b) :
    v992012 (4 ^ g + card (w935068 g 2 → w935068 g M) * b) (w875034 (η := η) n) := by
  classical
  unfold w875034
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, w440527]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X, Finset.sum_const, Finset.card_univ, w870290, smul_eq_mul, mul_one]
    omega
  · refine (w801087 _ _).trans ?_
    have h1 : ∀ σ, ∑ a ∈ (C (n σ) * w440527 (η := η) σ).support,
        ((C (n σ) * w440527 (η := η) σ).coeff a).natAbs ≤ b := by
      intro σ
      rw [w655955, C_mul_monomial, mul_one]
      exact (Finset.sum_le_sum_of_subset support_monomial_subset).trans (by simpa using hn σ)
    refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
theorem w885085 (P : w466598 g M) {B : ℕ} (n₂ : (w935068 g 2 → w935068 g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → w908040 σ) (h₂ : w692956 M n₂ ≠ 0) (hB : ∀ σ, (n₂ σ).natAbs ≤ B)
    (σ₀ : w935068 g 2 → w935068 g M) (w645331 : w908040 σ₀)
    (h₀ : (w890875 M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.v185394 ℤ), r ≤ card (w935068 g 2 → w935068 g M) + 1 ∧
      (∀ k, v992012 (4 ^ g + card (w935068 g 2 → w935068 g M) * (B + 1)) (ch k)) ∧
      (∀ k, (ch k).IsWeightedHomogeneous P.v668546 (4 ^ g)) ∧
      (∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ, (∀ σ, n σ ≠ 0 → w908040 σ) ∧
        aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n)) ∧
      (∀ k, aeval P.w763552 (ch k) ≠ 0) ∧
      (∀ σ, w908040 σ → (w890875 M σ).1 ≠ 0 → ∃ k,
        aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w890875 M σ).1) ∧
      ∃ k₁ k₂, aeval P.w763552 (ch k₁) = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1 ∧
        aeval P.w763552 (ch k₂) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂) := by
  classical
  let w655975 : Option {σ : w935068 g 2 → w935068 g M //
      w908040 σ ∧ (w890875 M σ).1 ≠ 0} → (w935068 g 2 → w935068 g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have w986807 : ∀ o σ, w655975 o σ ≠ 0 → w908040 σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [w655975, hs] at h
  have hnB : ∀ o σ, (w655975 o σ).natAbs ≤ B + 1 := by
    rintro (_ | σ') σ
    · exact (hB σ).trans (Nat.le_succ B)
    · dsimp only [w655975, Option.elim]
      split_ifs <;> simp
  have hte : ∀ σ', w692956 M (w655975 (some σ')) = (w890875 M σ'.1).1 := by
    intro σ'
    simp [w655975, w692956]
  have hnz : ∀ o, w692956 M (w655975 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : w935068 g 2 → w935068 g M //
    w908040 σ ∧ (w890875 M σ).1 ≠ 0})
  refine ⟨_, fun k => w875034 (w655975 (e.symm k)), ?_, fun k => w399502 _ (hnB _),
    fun k => P.w403804 _,
    fun k => ⟨_, w986807 _, P.w803989 _⟩, fun k => ?_, fun σ hσ w732630 => ⟨e (some ⟨σ, hσ, w732630⟩), ?_⟩,
    e (some ⟨σ₀, w645331, h₀⟩), e none, ?_, ?_⟩
  · rw [Fintype.card_option]
    exact Nat.add_le_add_right (Fintype.card_subtype_le _) 1
  · rw [P.w803989]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (w034115 g) (w951984 g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.w803989, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.w803989, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.w803989]
    rfl

end w439130.w611278.w808686

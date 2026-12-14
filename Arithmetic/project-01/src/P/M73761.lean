import Mathlib
set_option autoImplicit false

namespace w249175.P.w900565
open Matrix Equiv
variable {α ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem v015178 (M : Matrix ι ι K) (i j : ι) : M.adjugate j i =
    ((of fun j (σ : Perm ι) => if σ i = j then ((Perm.sign σ : ℤ) : K) else 0) *ᵥ fun σ => ∏ l, M.updateRow i 1 l (σ l)) j := by
  rw [adjugate_apply, ← det_transpose, det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, of_apply]
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i, updateRow_self, updateRow_self,
    Finset.prod_congr rfl (g := fun l => M.updateRow i 1 l (σ l)) fun l h => by rw [updateRow_ne (by simpa using h), updateRow_ne (by simpa using h)]]
  simp [Pi.single_apply]

theorem w897455 (r : α → ι → K) : ∃ G : Matrix ι ι K, (∀ i a, G i ⬝ᵥ r a = 0) ∧ (∀ p, (∀ a, p ⬝ᵥ r a = 0) → p = ∑ i, p i • G i) ∧ (∀ i j, G j = 0 ∨ G i j = 0 ∨ G i j = 1) ∧
    ∀ i, G i = 0 ∨ G i i = 1 ∧ ∃ c ≠ (0 : K), ∃ M : Matrix ι ι K, (∀ l, M l ∈ Set.range r ∨ ∀ j, M l j = 0 ∨ M l j = 1) ∧
      G i = c • (of fun j (σ : Perm ι) => if σ i = j then ((Perm.sign σ : ℤ) : K) else 0) *ᵥ fun σ => ∏ l, M l (σ l) := by
  obtain ⟨J, ⟨M, d, m1, w066881⟩, w382937⟩ := Set.exists_max_image {J : Finset ι | ∃ M : Matrix ι ι K, M.det ≠ 0 ∧ (∀ i ∈ J, M i ∈ Set.range r) ∧ ∀ i ∉ J, M i = Pi.single i 1}
    Finset.card (Set.toFinite _) ⟨∅, 1, by simp, by simp, fun i _ => funext fun j => by simp [one_apply, Pi.single_apply, eq_comm]⟩
  have e : ∀ i, ∀ j ∉ J, M.det⁻¹ * M.adjugate j i = if j = i then 1 else 0 := fun i j h => by
    have := congrFun (congrFun (mul_adjugate M) j) i
    rw [mul_apply', w066881 j h, single_one_dotProduct] at this
    rw [this, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ d, one_apply]
  refine ⟨fun i => if i ∈ J then 0 else M.det⁻¹ • fun j => M.adjugate j i, fun i a => ?_, fun p h => ?_, fun i j => ?_, fun i => ?_⟩
  · by_cases c : i ∈ J
    · simp [c]
    have : (M.updateRow i (r a)).det = 0 := by
      by_contra n
      have := w382937 (insert i J) ⟨_, n, fun l m => by
        by_cases k : l = i
        · rw [k, updateRow_self]; exact ⟨a, rfl⟩
        · rw [updateRow_ne k]; exact m1 l ((Finset.mem_insert.1 m).resolve_left k), fun l m => by
        rw [Finset.mem_insert, not_or] at m
        rw [updateRow_ne m.1, w066881 l m.2]⟩
      rw [Finset.card_insert_of_notMem c] at this
      omega
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose] at this
    simp only [c, ite_false, smul_dotProduct]
    exact smul_eq_zero_of_right _ this
  · have : p = M.det⁻¹ • M.adjugate *ᵥ M *ᵥ p := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, inv_smul_smul₀ d]
    refine this.trans (funext fun j => ?_)
    rw [Pi.smul_apply, mulVec, dotProduct, Finset.smul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show M.det⁻¹ * (M.adjugate j i * (M i ⬝ᵥ p)) = _
    by_cases c : i ∈ J
    · obtain ⟨a, k⟩ := m1 i c
      simp [c, ← k, dotProduct_comm (r a), h a]
    · simp only [c, ite_false, w066881 i c, single_one_dotProduct, Pi.smul_apply, smul_eq_mul]
      ring
  · by_cases c : j ∈ J
    · simp [c]
    by_cases c' : i ∈ J
    · simp [c']
    simp only [c', ite_false, Pi.smul_apply, smul_eq_mul, e i j c]
    split_ifs <;> simp
  · by_cases c : i ∈ J
    · simp [c]
    simp only [c, ite_false]
    refine .inr ⟨(e i i c).trans (by simp), _, inv_ne_zero d, M.updateRow i 1, fun l => ?_, congrArg _ (funext (v015178 M i))⟩
    by_cases k : l = i
    · simp [k]
    rw [updateRow_ne k]
    exact (em (l ∈ J)).imp (m1 l) fun n j => by by_cases u : j = l <;> simp [w066881 l n, u]

omit [DecidableEq ι] in
theorem w046201 {k : Type} [Field k] [Algebra k K] {r : α → ι → K} (h : ∀ (s : K ≃ₐ[k] K) a, ∃ a', ∃ c : K, c ≠ 0 ∧ s ∘ r a = c • r a') {G : Matrix ι ι K}
    (g1 : ∀ i a, G i ⬝ᵥ r a = 0) (g2 : ∀ p, (∀ a, p ⬝ᵥ r a = 0) → p = ∑ i, p i • G i) (w731638 : ∀ i j, G j = 0 ∨ G i j = 0 ∨ G i j = 1) (s : K ≃ₐ[k] K) (i : ι) : s ∘ G i = G i := by
  refine (g2 _ fun a => ?_).trans ((Finset.sum_congr rfl fun j _ => ?_).trans (g2 _ (g1 i)).symm)
  · obtain ⟨a', c, -, e⟩ := h s.symm a
    have : s (G i ⬝ᵥ (s.symm ∘ r a)) = 0 := by rw [e, dotProduct_smul, g1, smul_zero, map_zero]
    simpa [dotProduct] using this
  · rcases w731638 i j with z | z | z <;> simp [z]

theorem w296829 (n : ℕ) : Real.log n.factorial ≤ n * n := by
  refine (Real.log_le_log (by positivity) (Nat.cast_le.2 n.factorial_le_pow)).trans ?_
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) n.cast_nonneg

end w249175.P.w900565

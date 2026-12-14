import P.M12584

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

variable {ι B K : Type} [DecidableEq B] [Field K] {r : ℕ}

private theorem w459253 (β : ι → B) (d : ι →₀ ℕ) (b : B) :
    Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d b = ∑ l ∈ d.support, if b = β l then d l else 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem w913806 {H : MvPolynomial (Fin r × ι) K} {k : Fin r → ℕ}
    (h : H.IsWeightedHomogeneous (fun l => Pi.single l.1 1) k) (x : Fin r → ι → K) (j : Fin r) :
    (aeval (fun v : Fin r × ι => if j = v.1 then X v.2 else C (x v.1 v.2)) H : MvPolynomial ι K).IsHomogeneous (k j) := by
  rw [H.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, ← h (mem_support_iff.1 hd), w459253, algebraMap_eq, Finsupp.prod]
  refine IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun v _ => ?_) _
  split_ifs
  · exact isHomogeneous_X_pow _ _
  · rw [← map_pow]
    exact isHomogeneous_C _ _

private theorem w984678 (H : MvPolynomial (Fin r × ι) K) (x : Fin r → ι → K) (j : Fin r) (y : ι → K) :
    eval y (aeval (fun v : Fin r × ι => if j = v.1 then X v.2 else C (x v.1 v.2)) H : MvPolynomial ι K) =
      eval (fun v => update x j y v.1 v.2) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp, aeval_X, eval_X]
    congr 1
    split_ifs with w573381
    · subst w573381
      simp
    · simp [update_of_ne (Ne.symm w573381)]

theorem w011285.w570516 [Fintype B] {β : ι → B} {H : MvPolynomial ι K} (h : w011285 β H) {κ : B → K}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → K) : eval (fun l => κ (β l) * x l) H = 0 ↔ eval x H = 0 := by
  obtain ⟨k, hk⟩ := h
  have key : eval (fun l => κ (β l) * x l) H = (∏ b, κ b ^ k b) * eval x H := by
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 : ∏ b, κ b ^ k b = ∏ l ∈ d.support, κ (β l) ^ d l := by
      rw [← hk (mem_support_iff.1 hd)]
      simp only [w459253, ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp [pow_ite]
    simp only [mul_pow, Finset.prod_mul_distrib, h1]
    ring
  rw [key, mul_eq_zero, or_iff_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))]

theorem w011285.w234218 {S T : Set (ι → K)} {k : ℕ}
    (hST : ∀ (Q : MvPolynomial ι K) (n : ℕ), n ≤ k → Q.IsHomogeneous n → (∀ x ∈ S, eval x Q = 0) → ∀ x ∈ T, eval x Q = 0)
    {H : MvPolynomial (Fin r × ι) K} (h : w011285 Prod.fst H) (hk : H.totalDegree ≤ k)
    (hS : ∀ x : Fin r → ι → K, (∀ j, x j ∈ S) → eval (fun v => x v.1 v.2) H = 0)
    (x : Fin r → ι → K) (hx : ∀ j, x j ∈ T) : eval (fun v => x v.1 v.2) H = 0 := by
  obtain ⟨m, hm⟩ := h
  rcases eq_or_ne H 0 with rfl | h0
  · simp
  have hle : ∀ j, m j ≤ k := fun j => by
    obtain ⟨d, hd⟩ := exists_coeff_ne_zero h0
    rw [← hm hd, w459253]
    refine le_trans ?_ ((le_totalDegree (mem_support_iff.2 hd)).trans hk)
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs <;> simp
  have key : ∀ (s : Finset (Fin r)) (x : Fin r → ι → K), (∀ j ∈ s, x j ∈ T) → (∀ j ∉ s, x j ∈ S) →
      eval (fun v => x v.1 v.2) H = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x _ h2 => hS x fun j => h2 j (Finset.notMem_empty j)
    | insert j s hj ih =>
      intro x h1 h2
      have := hST _ _ (hle j) (w913806 hm x j) (fun y hy => ?_) (x j) (h1 j (Finset.mem_insert_self j s))
      · rwa [w984678, update_eq_self] at this
      · rw [w984678]
        refine ih _ (fun i hi => ?_) fun i hi => ?_
        · rw [update_of_ne (by rintro rfl; exact hj hi)]
          exact h1 i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rwa [update_self]
          · rw [update_of_ne hij]
            exact h2 i (by simp [hij, hi])
  exact key Finset.univ x (fun j _ => hx j) fun j hj => absurd (Finset.mem_univ j) hj

theorem w011285.w060488 [Infinite K] {A : Type} {p : A → ι → K}
    (hp : ∀ (Q : MvPolynomial ι K) (n : ℕ), Q.IsHomogeneous n → (∀ a, eval (p a) Q = 0) → Q = 0)
    {H : MvPolynomial (Fin r × ι) K} (h : w011285 Prod.fst H) (h0 : H ≠ 0) :
    ∃ a : Fin r → A, eval (fun v => p (a v.1) v.2) H ≠ 0 := by
  by_contra w713276
  push Not at w713276
  refine h0 (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine h.w234218 (S := range p) (T := univ) (fun Q n _ hQ hz z _ => ?_) le_rfl (fun x hx => ?_)
    (fun j l => y (j, l)) fun _ => mem_univ _
  · rw [hp Q n hQ fun a => hz _ (mem_range_self a), map_zero]
  · choose a ha using hx
    simpa only [ha] using w713276 a

end w974679

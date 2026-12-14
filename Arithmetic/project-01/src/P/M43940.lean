import Mathlib

set_option autoImplicit false
noncomputable section

open MvPolynomial

namespace w675311.w927181
variable {N : ℕ} {k : Type} [Field k]

theorem w145791 {p : MvPolynomial (Fin N) k} {e : ℕ} (hp : p.IsHomogeneous e) (c : k) (x : Fin N → k) : eval (c • x) p = eval x p * c ^ e := by
  rw [eval_eq', eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = e := by
    rw [← hp (mem_support_iff.1 hm)]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem v532100 (p : MvPolynomial (Fin N) k) (x : Fin N → k) : ∃ q : Polynomial k, (∀ c, q.eval c = eval (c • x) p) ∧ ∀ e, q.coeff e = eval x (homogeneousComponent e p) := by
  refine ⟨∑ i ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i p)), fun c => ?_, fun e => ?_⟩
  · conv_rhs => rw [← sum_homogeneousComponent p]
    rw [map_sum, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_monomial, w145791 (homogeneousComponent_isHomogeneous i p)]
  · rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single e]
    · rw [Polynomial.coeff_monomial_same]
    · exact fun i _ h => Polynomial.coeff_monomial_of_ne _ h.symm
    · intro h
      rw [homogeneousComponent_eq_zero e p (by simpa using h), map_zero, map_zero, Polynomial.coeff_zero]

theorem v852754 [Infinite k] (q : Polynomial k) (h : ∀ c, c ≠ 0 → q.eval c = 0) : q = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot q ((Set.finite_singleton (0 : k)).infinite_compl.mono fun c hc => h c hc)

theorem comp [Infinite k] {p : MvPolynomial (Fin N) k} {x : Fin N → k} (h : ∀ c : k, c ≠ 0 → eval (c • x) p = 0) (e : ℕ) : eval x (homogeneousComponent e p) = 0 := by
  obtain ⟨q, w087246, w105579⟩ := v532100 p x
  rw [← w105579, v852754 q fun c hc => (w087246 c).trans (h c hc), Polynomial.coeff_zero]

theorem w440493 (I P : Ideal (MvPolynomial (Fin N) k)) (x : Fin N → k) (h : ∀ f ∈ P, ∃ h, eval x h ≠ 0 ∧ h * f ∈ I) : ∃ h, eval x h ≠ 0 ∧ ∀ f ∈ P, h * f ∈ I := by
  classical
  obtain ⟨S, rfl⟩ := IsNoetherian.noetherian P
  choose! u u1 w780697 using h
  refine ⟨∏ f ∈ S, u f, ?_, fun f hf => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f hf => u1 f (Submodule.subset_span hf)
  · refine (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ (∏ f ∈ S, u f)) I)).2 (fun g hg => ?_) hf
    show (∏ f ∈ S, u f) * g ∈ I
    rw [← Finset.prod_erase_mul S u hg, mul_assoc]
    exact I.mul_mem_left _ (w780697 g (Submodule.subset_span hg))

theorem split [IsAlgClosed k] (V : Set (Fin N → k)) (I : Ideal (MvPolynomial (Fin N) k)) (hI : ∀ f ∈ I, ∀ x ∈ V, eval x f = 0)
    (hV : ∀ x, x ≠ 0 → (∀ f ∈ I, eval x f = 0) → x ∈ V) (hc : ∀ x ∈ V, ∀ c : k, c ≠ 0 → c • x ∈ V)
    (loc : ∀ x ∈ V, ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ I) {x₀ : Fin N → k} (h₀ : x₀ ∈ V) :
    ∃ (P : Ideal (MvPolynomial (Fin N) k)) (e : ℕ) (a : Fin N → MvPolynomial (Fin N) k), P.IsPrime ∧ I ≤ P ∧ (∀ l, (a l).IsHomogeneous e) ∧ (∀ l, eval x₀ (a l) = 0) ∧
      ∀ x ∈ V, ((∀ p ∈ P, eval x p = 0) ∧ ∀ l, eval x (a l) = 0) ∨ ∀ l, eval x (a l) = x l ^ e := by
  obtain ⟨P, w462872, hP⟩ := loc x₀ h₀
  have le : ∀ {x : Fin N → k} {P : Ideal (MvPolynomial (Fin N) k)}, (∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ I) → I ≤ P := fun h f hf => (h f).2 ⟨1, by simp, by simpa⟩
  have z₀ : ∀ p ∈ P, eval x₀ p = 0 := fun p hp => by
    obtain ⟨h, h1, h2⟩ := (hP p).1 hp
    exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (hI _ h2 x₀ h₀))).resolve_left h1
  obtain ⟨u, u1, w780697⟩ := w440493 I P x₀ fun f hf => (hP f).1 hf
  have key : ∀ x ∈ V, (∀ p ∈ P, eval x p = 0) → ∃ h, eval x h ≠ 0 ∧ ∀ f ∈ P, h * f ∈ I := fun x hx z => by
    obtain ⟨Q, w132485, hQ⟩ := loc x hx
    refine w440493 I P x fun f hf => (hQ f).1 ((w132485.mem_or_mem (le hQ (w780697 f hf))).resolve_left fun m => ?_)
    obtain ⟨h, h1, h2⟩ := (hQ u).1 m
    exact (w462872.mem_or_mem (le hP h2)).elim (fun m => h1 (z h m)) fun m => u1 (z₀ u m)
  have cn : ∀ x ∈ V, (∀ p ∈ P, eval x p = 0) → ∀ c : k, ∀ p ∈ P, eval (c • x) p = 0 := fun x hx z c p hp => by
    obtain ⟨h, h1, h2⟩ := key x hx z
    obtain ⟨q, w087246, -⟩ := v532100 p x
    obtain ⟨r, r1, -⟩ := v532100 h x
    have := v852754 (r * q) fun c hc' => by
      rw [Polynomial.eval_mul, w087246, r1, ← map_mul]
      exact hI _ (h2 p hp) _ (hc x hx c hc')
    rw [← w087246, (mul_eq_zero.1 this).resolve_left fun e => h1 (by rw [← one_smul k x, ← r1, e, Polynomial.eval_zero]), Polynomial.eval_zero]
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal (MvPolynomial (Fin N) k), ∀ h, h ∈ Q ↔ ∀ f ∈ P, h * f ∈ I := ⟨I.colon P, fun h => Submodule.mem_colon⟩
  have w570589 : ∀ l, ∃ e, (X l : MvPolynomial (Fin N) k) ^ e ∈ P ⊔ Q := fun l => by
    show X l ∈ (P ⊔ Q).radical
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff]
    intro x hx
    have hx : ∀ p ∈ P ⊔ Q, eval x p = 0 := mem_zeroLocus_iff.1 hx
    by_contra hn
    have z : ∀ p ∈ P, eval x p = 0 := fun p hp => hx p (Ideal.mem_sup_left hp)
    obtain ⟨h, h1, h2⟩ := key x (hV x (fun e => hn (by simp [e])) fun f hf => z f (le hP hf)) z
    exact h1 (hx h (Ideal.mem_sup_right ((hQ h).2 h2)))
  choose e he using w570589
  choose a ha b hb hab using fun l => Submodule.mem_sup.1 (Ideal.pow_mem_of_pow_mem _ (he l) (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)))
  refine ⟨P, ∑ l, e l, fun l => homogeneousComponent _ (a l), w462872, le hP, fun l => homogeneousComponent_isHomogeneous _ _,
    fun l => comp (fun c _ => cn x₀ h₀ z₀ c _ (ha l)) _, fun x hx => ?_⟩
  by_cases z : ∀ p ∈ P, eval x p = 0
  · exact Or.inl ⟨z, fun l => comp (fun c _ => cn x hx z c _ (ha l)) _⟩
  refine Or.inr fun l => ?_
  have h1 : eval x (homogeneousComponent (∑ l, e l) (b l)) = 0 := comp (fun c c0 => by
    by_contra hn
    refine z fun p hp => ?_
    have := cn _ (hc x hx c c0) (fun p hp => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (hI _ ((hQ _).1 (hb l) p hp) _ (hc x hx c c0)))).resolve_left hn) c⁻¹ p hp
    rwa [inv_smul_smul₀ c0] at this) _
  have h2 := congrArg (fun p => eval x (homogeneousComponent (∑ l, e l) p)) (hab l)
  simp only [map_add, h1, add_zero] at h2
  rw [h2, homogeneousComponent_of_mem (isHomogeneous_X_pow l _), if_pos rfl, map_pow, eval_X]
end w675311.w927181

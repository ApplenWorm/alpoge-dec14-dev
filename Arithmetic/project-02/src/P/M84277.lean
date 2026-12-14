import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w320924 : w537049 := by
  intro cl hK hN hI hF k F _ _ _ _ X hg E E' i s hs hs0
  obtain ⟨hloc, w537204⟩ := hK k F X
  obtain ⟨r, u, q, hu, hq, w281942, w880555, rfl⟩ := hN k F F _ _ s hs.1
  have := cl.w807625 k F
  obtain ⟨l₀, -⟩ := Finset.nonempty_of_sum_ne_zero hs0
  obtain ⟨Q, hQ⟩ := (Set.finite_iUnion fun l => cl.w907986 k F _ (hq.ne_zero l)).exists_notMem
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hQ
  have hg0 : ∑ l, Q.val (q l) • u l ≠ 0 := fun h =>
    (Q.v385516 cl (hq.ne_zero l₀) (Or.inr (hQ l₀).ge)).2 (hQ l₀) (Fintype.linearIndependent_iff.1 hu _ h l₀)
  obtain ⟨P, hP⟩ := (((Set.finite_iUnion fun l => cl.w907986 k F _ (hu.ne_zero l)).union
    (cl.w907986 k F _ hg0)).insert Q).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not] at hP
  obtain ⟨σ, hσ, T, hT, hfix⟩ := hI k F X hg P Q hP.1
  have w766643 : Algebra.TensorProduct.productMap (AlgHom.id k F) (σ : F →ₐ[k] F) (∑ l, u l ⊗ₜ[k] q l) =
      ∑ l, u l * σ (q l) := by simp
  have h0 : ∑ l, u l * σ (q l) ≠ 0 := fun h => by
    have : P.v494659 1 (∑ l, u l * σ (q l) - ∑ l, Q.val (q l) • u l) := by
      rw [← Finset.sum_sub_distrib]
      refine P.w479887 cl.w252861 _ _ _ fun l _ => ?_
      have h1 : P.v494659 1 (σ (q l - algebraMap k F (Q.val (q l)))) :=
        (Q.w424189 cl (Or.inr (hQ l).ge)).imp (fun h => by rw [h, map_zero]) fun h => by rwa [hσ]
      have h2 := P.w058150 cl.w633397 (Or.inr (hP.2.1 l).ge) h1
      rwa [zero_add, map_sub, σ.commutes, mul_sub, mul_comm _ (algebraMap k F _), ← Algebra.smul_def] at h2
    rw [h, zero_sub, P.w428718 (neg_ne_zero.2 hg0), P.v755959 cl.w633397, hP.2.2] at this
    omega
  let φ : w205338 k F F := ⟨σ.toRingEquiv, .refl k, σ.commutes⟩
  let τ := Equiv.ofBijective _ (w877358.w455234 φ)
  have tr : ∀ R f, (τ R).v121985 (σ f) = R.v121985 f := fun R f => (cl.w716734 k F F φ R f).1
  have mem : ∑ l, u l * σ (q l) ∈ w169090 k (E + E'.equivMapDomain τ) := sum_mem fun l _ =>
    (w537204 E).2.1 _ _ (w281942 l) _ ((cl.w335429 k F _ _).2 fun R => by
      obtain ⟨R, rfl⟩ := τ.surjective R
      rw [Finsupp.equivMapDomain_apply, τ.symm_apply_apply]
      exact Or.inr (tr R _ ▸ (R.w428718 (hq.ne_zero l)).1 ((cl.w335429 k F _ _).1 (w880555 l) R)))
  have bound := (w537204 _).2.2.2.2.2.1 _ mem h0 T
  have deg : v211053.v957260 (E'.equivMapDomain τ) = E'.v957260 := Finsupp.sum_equivMapDomain _ _ _
  rw [w763942, deg] at bound
  refine le_trans ?_ ((Finset.card_nsmul_le_sum T _ (i : ℤ) fun R hR => ?_).trans bound)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
  · have e : τ R = R := w086525 (by
      ext f
      obtain ⟨f, rfl⟩ := σ.surjective f
      rw [cl.w130204, cl.w130204, w877358.v494659, w877358.v494659, tr, hfix R hR])
    have := hF k F X σ R (-E R) (-E' R) i (hfix R hR) _ ⟨w570544
      (fun f hf => (hloc _ _ _).2 ((cl.w335429 k F _ _).1 hf R))
      (fun f hf => (hloc _ _ _).2 ((cl.w335429 k F _ _).1 hf R)) hs.1, hs.2⟩
    rw [w766643, R.w428718 h0] at this
    rw [Finsupp.add_apply, Finsupp.equivMapDomain_apply, τ.symm_apply_eq.2 e.symm]
    omega

end w439130.w902588.v878938

import Mathlib
import P.M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w920401.B

open Filter Topology Finset

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem v049081 (k : ℕ) : W ([] : List (w523590 ι)) ^ k ≤ Submodule.span ℝ
    ((fun (γ : ι → ℕ) (x : ι → ℝ) => ∏ j, x j ^ γ j) '' (Fintype.piFinset fun _ : ι => range (k + 1))) := by
  induction k with
  | zero => exact (pow_zero _).trans_le (Submodule.one_le.2 (Submodule.subset_span ⟨fun _ => 0, by simp, funext fun x => by simp⟩))
  | succ k ih =>
    refine (pow_succ _ _).trans_le ((mul_le_mul_left ih _).trans ((Submodule.span_mul_span _ _ _).trans_le (Submodule.span_mono ?_)))
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, (rfl | ⟨i, rfl⟩) | h, rfl⟩
    · exact ⟨γ, Fintype.mem_piFinset.2 fun j => mem_range.2 ((mem_range.1 (Fintype.mem_piFinset.1 hγ j)).trans (by omega)),
        (mul_one _).symm⟩
    · refine ⟨γ + Pi.single i 1, Fintype.mem_piFinset.2 fun j => mem_range.2 ?_, funext fun x => by
        simp only [Pi.add_apply, pow_add, prod_mul_distrib]; simp [Pi.single_apply]⟩
      have := mem_range.1 (Fintype.mem_piFinset.1 hγ j)
      rw [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    · simp at h

omit [Fintype ι] [DecidableEq ι] in
theorem v459462 {κ : Type} {V : Submodule ℝ (w523590 ι)} (s : Finset κ) {f : κ → w523590 ι} (h : ∀ i ∈ s, f i ∈ V) :
    ∏ i ∈ s, f i ∈ V ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => exact (pow_zero V).ge (Submodule.one_le.1 le_rfl)
  | cons i s hi ih =>
    rw [prod_cons, card_cons, pow_succ']
    exact Submodule.mul_mem_mul (h i (mem_cons_self _ _)) (ih fun j hj => h j (mem_cons_of_mem hj))

theorem v255836 {A : Type} [Fintype A] {k : ℕ} {H : ι → w523590 ι} {pt : A → ι → ℝ} {δ : A → w523590 ι} (hH : ∀ j, Differentiable ℝ (H j))
    (hδ : ∀ a, Continuous (δ a)) (h0 : ∀ a b, δ a (pt b) = 0 ↔ a ≠ b) (hp : ∀ a, (∀ i, H i (pt a) = 0) ∧ w799124 H (pt a)) :
    LinearIndependent ℝ fun i : A × (ι → Fin k) => δ i.1 * ∏ j, H j ^ (i.2 j : ℕ) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg w674330 => by_contra fun h1 => ?_
  obtain ⟨⟨a, β⟩, m1, w066881⟩ := exists_min_image (univ.filter fun i => g i ≠ 0) (fun i => ∑ j, (i.2 j : ℕ)) ⟨w674330, by simpa⟩
  simp only [mem_filter, mem_univ, true_and] at m1 w066881
  have Q : ∑ i : A × (ι → Fin k), MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (i.2 j : ℕ))
      (g i * δ i.1 (pt a) * 0 ^ (∑ j, (i.2 j : ℕ) - ∑ j, (β j : ℕ))) = 0 := MvPolynomial.funext fun η => by
    obtain ⟨ξ, hξ⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero
      (LinearMap.pi fun j => (fderiv ℝ (H j) (pt a)).toLinearMap)).2 fun ξ e => (hp a).2 ξ (congrFun e)) η
    have d : ∀ j, HasDerivAt (fun t : ℝ => H j (pt a + t • ξ)) (η j) 0 := fun j =>
      congrFun hξ j ▸ (hH j _).hasFDerivAt.hasLineDerivAt ξ
    have c : ContinuousAt (fun t : ℝ => ∑ i : A × (ι → Fin k), g i * δ i.1 (pt a + t • ξ) *
        t ^ (∑ j, (i.2 j : ℕ) - ∑ j, (β j : ℕ)) * ∏ j, dslope (fun t : ℝ => H j (pt a + t • ξ)) 0 t ^ (i.2 j : ℕ)) 0 :=
      tendsto_finsetSum _ fun i _ => (((continuous_const.mul ((hδ i.1).comp (by fun_prop))).mul (continuous_pow _)).tendsto 0).mul
        (tendsto_finsetProd _ fun j _ => (continuousAt_dslope_same.2 (d j).differentiableAt).tendsto.pow _)
    have e := tendsto_nhds_unique_of_eventuallyEq (c.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (tendsto_const_nhds (x := 0)) (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) =>
        mul_left_cancel₀ (pow_ne_zero (∑ j, (β j : ℕ)) ht) (by
          rw [mul_zero, mul_sum]
          refine (sum_congr rfl fun i _ => ?_).trans ((Finset.sum_apply _ _ _).symm.trans (congrFun hg (pt a + t • ξ)))
          have s : ∀ j, H j (pt a + t • ξ) = t * dslope (fun t : ℝ => H j (pt a + t • ξ)) 0 t := fun j => by
            simpa [(hp a).1 j] using (sub_smul_dslope (fun t : ℝ => H j (pt a + t • ξ)) 0 t).symm
          rcases eq_or_ne (g i) 0 with z | z
          · simp [z]
          simp only [Pi.smul_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, smul_eq_mul]
          rw [prod_congr rfl fun j _ => congrArg (· ^ (i.2 j : ℕ)) (s j)]
          simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
          rw [← pow_mul_pow_sub t (w066881 i z)]
          ring))
    simp only [dslope_same, (d _).deriv, zero_smul, add_zero] at e
    simpa [MvPolynomial.eval_monomial, Finsupp.prod_fintype] using e
  have q := congrArg (·.coeff (Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ))) Q
  rw [MvPolynomial.coeff_sum, sum_eq_single (a, β) (fun i _ n => ?_) (by simp)] at q
  · simp [m1, h0] at q
  rw [MvPolynomial.coeff_monomial]
  split_ifs with e
  · rw [(h0 _ _).2 fun e' => n (Prod.ext e' (funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) j))),
      mul_zero, zero_mul]
  · rfl

theorem v728609 {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E] {v : I → E} {s : Finset E} (li : LinearIndependent ℝ v)
    (h : ∀ i, v i ∈ Submodule.span ℝ (s : Set E)) : Fintype.card I ≤ s.card :=
  (LinearIndependent.of_comp (Submodule.subtype _) (v := fun i => ⟨_, h i⟩) li).fintype_card_le_finrank.trans
    (finrank_span_finset_le_card s)

theorem w732611 : w655437 → w584708 := by
  intro alg N D ι _ _ L H P hN hL _ hH hP
  classical
  obtain rfl := List.length_eq_zero_iff.1 hL
  subst hN
  have mono := fun D => (alg.1 ι [] 0 D).1
  have w942729 := fun D f h => (((alg.1 ι [] 0 D).2.2.2.2.2.2.2 (by simp [w451596])).1 f h).1
  have ex : ∀ a b : P, ∃ f ∈ W ([] : List (w523590 ι)), f a ≠ 0 ∧ (a ≠ b → f b = 0) := fun a b => by
    have o : (1 : w523590 ι) ∈ W [] := Submodule.subset_span (.inl (.inl rfl))
    rcases eq_or_ne a b with e | e
    · exact ⟨1, o, one_ne_zero, fun h => absurd e h⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 e)
      exact ⟨_, sub_mem (Submodule.subset_span (.inl (.inr ⟨j, rfl⟩))) (Submodule.smul_mem _ (b.1 j) o),
        by simpa [sub_eq_zero] using hj, by simp⟩
  choose f f1 f2 w207706 using ex
  have m1 := fun a => v459462 univ fun b _ => f1 a b
  have li := v255836 (k := P.card + 1) (pt := Subtype.val) (δ := fun a => ∏ b, f a b) (fun j => (w942729 D _ (hH j) 1).differentiable one_ne_zero) (fun a => (w942729 _ _ (m1 a) 0).continuous)
    (fun a b => by
      rw [Finset.prod_apply, prod_eq_zero_iff]
      exact ⟨fun ⟨c, _, h⟩ e => f2 a c (e ▸ h), fun h => ⟨b, mem_univ _, w207706 a b h⟩⟩) fun a : P => hP a a.2
  have le := v049081 (ι := ι) (P.card + D * (P.card + 1) * Fintype.card ι)
  rw [← coe_image] at le
  have c := (v728609 li fun i => le (by
    have a : ∀ j, H j ^ (i.2 j : ℕ) ∈ W ([] : List (w523590 ι)) ^ (D * (P.card + 1)) := fun j =>
      mono _ _ (Nat.mul_le_mul_left D (i.2 j).2.le) ((pow_mul (W []) D _).ge (Submodule.pow_mem_pow _ (hH j) _))
    have b := Submodule.mul_mem_mul (m1 i.1) (v459462 univ fun j _ => a j)
    rwa [← pow_mul, ← pow_add, card_univ, Fintype.card_coe] at b)).trans card_image_le
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_piFinset, card_range,
    prod_const, card_univ] at c
  rw [show P.card + D * (P.card + 1) * Fintype.card ι + 1 = (D * Fintype.card ι + 1) * (P.card + 1) by ring, mul_pow] at c
  rw [pow_mul]
  exact (Nat.le_of_mul_le_mul_right c (by positivity)).trans (Nat.pow_le_pow_left
    (le_trans (by nlinarith [Nat.zero_le (D * Fintype.card ι)]) (Nat.le_self_pow (Nat.succ_ne_zero _) _)) _)

end

end w920401.B

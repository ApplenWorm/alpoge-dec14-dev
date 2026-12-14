import Mathlib
set_option autoImplicit false

namespace w675311.E.w966260
open MvPolynomial

theorem w942729 {σ k K : Type} [CommRing k] [CommRing K] (φ : k →+* K) {P : MvPolynomial σ k} {m : ℕ} (h : P.IsHomogeneous m) (t : K) (x : σ → K) :
    eval₂ φ (fun i => t * x i) P = t ^ m * eval₂ φ x P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [mul_pow]

theorem comp {σ τ k : Type} [CommRing k] {P : σ → MvPolynomial τ k} {e : ℕ} (hP : ∀ i, (P i).IsHomogeneous e) (e0 : 0 < e) (m : ℕ) (f : MvPolynomial σ k) :
    homogeneousComponent (e * m) (aeval P f) = aeval P (homogeneousComponent m f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    have h := isHomogeneous_monomial a (rfl : s.degree = s.degree)
    rw [homogeneousComponent_of_mem (h.aeval P hP), homogeneousComponent_of_mem h]
    by_cases z : m = s.degree
    · rw [if_pos z, if_pos (congrArg _ z)]
    · rw [if_neg z, if_neg fun y => z (Nat.eq_of_mul_eq_mul_left e0 y), map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem ev {σ τ k K : Type} [CommRing k] [CommRing K] (φ : k →+* K) (x : τ → K) (P : σ → MvPolynomial τ k) (f : MvPolynomial σ k) :
    eval₂ φ x (aeval P f) = eval₂ φ (fun i => eval₂ φ x (P i)) f := eval₂Hom_bind₁ φ x P f

theorem w265628 {N r : ℕ} {k : Type} [Field k] [Infinite k] (I : Ideal (MvPolynomial (Fin N) k)) (hI : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I)
    (h : ∀ l : Fin (r + 1) → MvPolynomial (Fin N) k, (∀ i, (l i).IsHomogeneous 1) → ∃ R : MvPolynomial (Fin (r + 1)) k, R ≠ 0 ∧ aeval l R ∈ I) :
    ∃ l : Fin r → MvPolynomial (Fin N) k, (∀ i, (l i).IsHomogeneous 1) ∧
      ∀ (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K), (x ≠ 0 ∧ ∀ f ∈ I, eval₂ φ x f = 0) → ∃ i, eval₂ φ x (l i) ≠ 0 := by
  refine Nat.decreasingInduction' (P := fun m => ∃ l : Fin m → MvPolynomial (Fin N) k, (∀ i, (l i).IsHomogeneous 1) ∧
    ∀ (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K), (x ≠ 0 ∧ ∀ f ∈ I, eval₂ φ x f = 0) → ∃ i, eval₂ φ x (l i) ≠ 0) (fun m _ hm ⟨l, hl, hz⟩ => ?_) (Nat.le_add_left r N)
    ⟨Fin.append X 0, Fin.addCases (fun i => by rw [Fin.append_left]; exact isHomogeneous_X k i) fun i => by rw [Fin.append_right]; exact isHomogeneous_zero _ _ _,
      fun K _ φ x hx => (Function.ne_iff.1 hx.1).elim fun i hi => ⟨Fin.castAdd r i, by rwa [Fin.append_left, eval₂_X]⟩⟩
  obtain ⟨R₀, w669257, hR⟩ := h (l ∘ Fin.castLE (Nat.succ_le_succ hm)) fun i => hl _
  rw [← aeval_rename] at hR
  replace w669257 := (map_ne_zero_iff _ (rename_injective _ (Fin.castLE_injective (Nat.succ_le_succ hm)))).2 w669257
  generalize rename (Fin.castLE (Nat.succ_le_succ hm)) R₀ = R at hR w669257
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d R ≠ 0 := by_contra fun z => w669257 (by
    rw [← sum_homogeneousComponent R]
    exact Finset.sum_eq_zero fun d _ => by_contra fun y => z ⟨d, y⟩)
  have h1 := hI _ hR (1 * d)
  rw [comp hl one_pos] at h1
  obtain ⟨a, ha⟩ : ∃ a, eval a (X 0 * homogeneousComponent d R) ≠ 0 := by_contra fun z =>
    mul_ne_zero (X_ne_zero 0) hd (MvPolynomial.funext fun a => by rw [map_zero]; exact by_contra fun y => z ⟨a, y⟩)
  rw [map_mul, eval_X] at ha
  refine ⟨fun i => C (a 0) * l i.succ - C (a i.succ) * l 0, fun i => ((hl _).C_mul _).sub ((hl _).C_mul _), fun K _ φ x hx => by_contra fun z => ?_⟩
  have a0 := (map_ne_zero φ).2 (left_ne_zero_of_mul ha)
  have e : ∀ i, eval₂ φ x (l i) = eval₂ φ x (l 0) / φ (a 0) * φ (a i) := Fin.cases (div_mul_cancel₀ _ a0).symm fun i => by
    have h2 : eval₂ φ x (C (a 0) * l i.succ - C (a i.succ) * l 0) = 0 := by_contra fun y => z ⟨i, y⟩
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C] at h2
    field_simp
    linear_combination h2
  obtain ⟨i, hi⟩ := hz K φ x hx
  have h3 := hx.2 _ h1
  rw [ev, _root_.funext e, w942729 φ (homogeneousComponent_isHomogeneous d R)] at h3
  rw [e] at hi
  exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hi)) (fun y => (map_ne_zero φ).2 (right_ne_zero_of_mul ha) ((eval₂_comp φ a _).trans y)) h3

theorem v105279 {σ k K : Type} [Field k] [Field K] [Algebra k K] (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k)
    (h : map (algebraMap k K) f ∈ I.map (map (algebraMap k K))) : f ∈ I := by
  let ι : K →ₐ[k] TensorProduct k (MvPolynomial σ k) K := Algebra.TensorProduct.includeRight
  let ψ := eval₂Hom ι.toRingHom fun i : σ => algebraMap (MvPolynomial σ k) _ (X i)
  have e : ψ.comp (map (algebraMap k K)) = algebraMap (MvPolynomial σ k) _ := ringHom_ext
    (fun c => by rw [RingHom.comp_apply, map_C, eval₂Hom_C]; exact (ι.commutes c).trans (IsScalarTower.algebraMap_apply k (MvPolynomial σ k) _ c))
    fun i => by rw [RingHom.comp_apply, map_X, eval₂Hom_X']
  have h1 := Ideal.mem_map_of_mem ψ h
  rw [Ideal.map_map, ← RingHom.comp_apply, e] at h1
  exact (Ideal.comap_map_eq_self_of_faithfullyFlat I).le h1

theorem v896483 {N e B : ℕ} {k J : Type} [Field k] [Fintype J] (G : J → MvPolynomial (Fin N) k) (d : J → ℕ) (hG : ∀ j, (G j).IsHomogeneous (d j) ∧ d j ≤ e) (e0 : 0 < e)
    (hz : ∀ x : Fin N → AlgebraicClosure k, x ≠ 0 → ¬ ∀ j, aeval x (G j) = 0)
    (w388209 : ∀ P : Fin N → MvPolynomial (Fin N) (AlgebraicClosure k), (∀ j, (P j).IsHomogeneous e) → (∀ i, ∃ m : ℕ, X i ^ m ∈ Ideal.span (Set.range P)) →
      ∀ i, X i ^ B ∈ Ideal.span (Set.range P)) {m : ℕ} (hm : N * B < m) (f : MvPolynomial (Fin N) k) (hf : f.IsHomogeneous m) : f ∈ Ideal.span (Set.range G) := by
  let K := AlgebraicClosure k
  let ε := (Fintype.equivFin (J × Fin N)).symm
  let P : _ → MvPolynomial (Fin N) K := fun u => X (ε u).2 ^ (e - d (ε u).1) * map (algebraMap k K) (G (ε u).1)
  have hP : ∀ u, (P u).IsHomogeneous e := fun u => by
    have := (isHomogeneous_X_pow (R := K) (ε u).2 (e - d (ε u).1)).mul ((hG (ε u).1).1.map (algebraMap k K))
    rwa [Nat.sub_add_cancel (hG _).2] at this
  obtain ⟨l, hl, h1⟩ := w265628 (r := N) (RingHom.ker (aeval P : MvPolynomial _ K →ₐ[K] _))
    (fun f hf m => by rw [RingHom.mem_ker, ← comp hP e0, RingHom.mem_ker.1 hf, map_zero]) fun l _ => by_contra fun z => by
      have h2 : AlgebraicIndependent K fun i => aeval P (l i) := algebraicIndependent_iff.2 fun R hR => by_contra fun y =>
        z ⟨R, y, (DFunLike.congr_fun (comp_aeval l (aeval P)) R).trans hR⟩
      have h3 := h2.cardinalMk_le_trdeg
      rw [trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_le] at h3
      omega
  have h2 := w388209 (fun i => aeval P (l i)) (fun i => by simpa only [mul_one] using (hl i).aeval P hP) fun i => by
    have h3 : (X i : MvPolynomial (Fin N) K) ∈ vanishingIdeal K (zeroLocus K (Ideal.span (Set.range fun i => aeval P (l i)))) := fun x hx => by_contra fun y => by
      rw [aeval_X] at y
      obtain ⟨j, hj⟩ := not_forall.1 (hz x fun z => y (congrFun z i))
      obtain ⟨t, ht⟩ := h1 K (algebraMap K K) (fun u => eval₂ (algebraMap K K) x (P u)) ⟨fun z => by
        have h4 : aeval x (P (ε.symm (j, i))) = 0 := congrFun z _
        simp only [P, Equiv.apply_symm_apply, map_mul, map_pow, aeval_X, aeval_map_algebraMap] at h4
        exact mul_ne_zero (pow_ne_zero _ y) hj h4, fun f hf => by rw [← ev, RingHom.mem_ker.1 hf, eval₂_zero]⟩
      exact ht ((ev _ x P _).symm.trans (hx _ (Ideal.subset_span ⟨t, rfl⟩)))
    rwa [vanishingIdeal_zeroLocus_eq_radical] at h3
  have h3 : ∀ i, (X i ^ B : MvPolynomial (Fin N) k) ∈ Ideal.span (Set.range G) := fun i => v105279 (K := K) _ _ (by
    rw [map_pow, map_X]
    refine Ideal.span_le.2 ?_ (h2 i)
    rintro _ ⟨t, rfl⟩
    have h4 := w942729 ((Ideal.Quotient.mk ((Ideal.span (Set.range G)).map (map (algebraMap k K)))).comp (algebraMap K _)) (hl t) 0 0
    rw [pow_one, zero_mul] at h4
    refine Ideal.Quotient.eq_zero_iff_mem.1 (((eval₂_comp_left _ _ _ _).trans (congrArg (eval₂ _ · _) (_root_.funext fun u => ?_))).trans h4)
    rw [zero_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self _)))))
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun s hs => ?_
  obtain ⟨i, hi⟩ : ∃ i, B ≤ s i := by_contra fun z => hm.not_ge ((hf.degree_eq_sum_deg_support hs).trans_le ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
    ((Finset.sum_le_card_nsmul _ _ B fun i _ => (not_le.1 fun y => z ⟨i, y⟩).le).trans_eq (by rw [Finset.card_fin, smul_eq_mul]))))
  refine Ideal.mem_of_dvd _ ?_ (h3 i)
  rw [X_pow_eq_monomial]
  exact monomial_dvd_monomial.2 ⟨.inr (Finsupp.single_le_iff.2 hi), one_dvd _⟩
end w675311.E.w966260

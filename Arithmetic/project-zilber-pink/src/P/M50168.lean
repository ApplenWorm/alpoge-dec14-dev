import P.M39829
import P.M23964

set_option autoImplicit false
noncomputable section
namespace w299695.X
open MvPolynomial
variable {k σ κ A : Type} [Field k] [CommRing A] [Algebra k A]

theorem w531995 {Q : MvPolynomial σ k} {n : ℕ} (hQ : Q.IsHomogeneous n) {m : σ →₀ ℕ} (hm : m ∈ Q.support) :
    ∑ i ∈ m.support, m i = n := by
  simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hm)

theorem w835049 {Q : MvPolynomial σ k} {n : ℕ} (hQ : Q.IsHomogeneous n) (c : A) (z : σ → A) :
    aeval (fun i => c * z i) Q = c ^ n * aeval z Q := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w531995 hQ hm]
  ring

theorem w356566 {Q : MvPolynomial σ k} {n : ℕ} (hQ : Q.IsHomogeneous n) (z : σ → A) :
    aeval (fun i => Polynomial.X * Polynomial.C (z i)) Q = Polynomial.X ^ n * Polynomial.C (aeval z Q) := by
  rw [w835049 hQ]
  congr 1
  exact (comp_aeval_apply z (Polynomial.CAlgHom (R := k)) Q).symm

theorem w429538 {P : MvPolynomial σ k} {z : σ → A}
    (h : aeval (fun i => Polynomial.X * Polynomial.C (z i)) P = 0) (n : ℕ) :
    aeval z (homogeneousComponent n P) = 0 := by
  by_cases c : n ≤ P.totalDegree
  · rw [← sum_homogeneousComponent P, map_sum] at h
    simp only [w356566 (homogeneousComponent_isHomogeneous _ P), Polynomial.X_pow_mul_C] at h
    have := congrArg (Polynomial.lcoeff A n) h
    rw [map_sum, map_zero] at this
    simpa only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_iff, c, if_true] using this
  · rw [homogeneousComponent_eq_zero _ _ (not_le.1 c), map_zero]

theorem w493493 {M : Type} [AddCommMonoid M] {P : MvPolynomial σ k} (φ : MvPolynomial σ k →+ M) (h : φ P ≠ 0) :
    ∃ n ≤ P.totalDegree, φ (homogeneousComponent n P) ≠ 0 := by
  rw [← sum_homogeneousComponent P, map_sum] at h
  obtain ⟨n, a, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨n, Nat.lt_succ_iff.1 (Finset.mem_range.1 a), b⟩

theorem w992329 [Infinite k] {Q : MvPolynomial σ k} {n : ℕ} (hQ : Q.IsHomogeneous n) (h : Q ≠ 0) (s : σ) :
    ∃ v : σ → k, v s = 1 ∧ aeval v Q ≠ 0 := by
  obtain ⟨x, hx⟩ := not_forall.1 fun c => mul_ne_zero (X_ne_zero s) h (MvPolynomial.funext (q := 0) c)
  rw [map_mul, eval_X, map_zero] at hx
  refine ⟨fun i => (x s)⁻¹ * x i, inv_mul_cancel₀ (left_ne_zero_of_mul hx), ?_⟩
  rw [w835049 hQ]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (left_ne_zero_of_mul hx))) (right_ne_zero_of_mul hx)

theorem w147863 (g : σ → Polynomial A) (hg : ∀ i, (g i).natDegree ≤ 1) (m : σ → ℕ) (s : Finset σ) :
    (∏ i ∈ s, g i ^ m i).natDegree ≤ ∑ i ∈ s, m i ∧
      (∏ i ∈ s, g i ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, (g i).coeff 1 ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have d : (g a ^ m a).natDegree ≤ m a := by simpa using Polynomial.natDegree_pow_le_of_le (m a) (hg a)
    have c := Polynomial.coeff_pow_of_natDegree_le (m := m a) (hg a)
    rw [mul_one] at c
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add d ih.1),
      by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le d ih.1, c, ih.2]⟩

theorem w211030 (B : Subalgebra k A) {Q : MvPolynomial σ k} {n : ℕ} (hQ : Q.IsHomogeneous n) {v : σ → k}
    (w573381 : aeval v Q ≠ 0) {u : A} {z : σ → A} (h : aeval z Q = 0) (hz : ∀ i, IsIntegral B (z i - v i • u)) :
    IsIntegral B u := by
  let R := integralClosure B A
  let g : σ → Polynomial R := fun i => Polynomial.C (algebraMap k R (v i)) * Polynomial.X + Polynomial.C ⟨_, hz i⟩
  have t := w147863 g fun i => Polynomial.natDegree_linear_le
  have e : aeval g Q = ∑ m ∈ Q.support, Polynomial.C (algebraMap k R (Q.coeff m)) * ∏ i ∈ m.support, g i ^ m i := by
    rw [aeval_def, eval₂_eq]; rfl
  refine isIntegral_trans (A := R) u ⟨Polynomial.C (algebraMap k R (aeval v Q)⁻¹) * aeval g Q,
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n ((Polynomial.natDegree_C_mul_le _ _).trans ?_) ?_, ?_⟩
  · rw [e]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_le _ _).trans ((t m _).1.trans (w531995 hQ hm).le)
  · have : (aeval g Q).coeff n = algebraMap k R (aeval v Q) := by
      rw [e, aeval_def, eval₂_eq, map_sum, ← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, ← w531995 hQ hm, (t m _).2]
      simp [g]
    rw [Polynomial.coeff_C_mul, this, ← map_mul, inv_mul_cancel₀ w573381, map_one]
  · have := comp_aeval_apply g ((Polynomial.aeval (R := R) u).restrictScalars k) Q
    rw [show (fun i => (Polynomial.aeval (R := R) u).restrictScalars k (g i)) = z from funext fun i => by
      simp only [g, AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      exact (congrArg (· + (z i - v i • u)) (Algebra.smul_def (v i) u).symm).trans (add_sub_cancel _ _), h] at this
    rw [← Polynomial.aeval_def, map_mul]
    exact mul_eq_zero_of_right _ this

theorem w788286 (u : A) (z : σ → A) (Q : MvPolynomial (Option σ) k) : aeval (fun o => o.elim u z) Q =
    Polynomial.eval₂ (aeval (R := k) z).toRingHom u (optionEquivLeft k σ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [optionEquivLeft_C]
  | add _ _ a b => rw [map_add, map_add, Polynomial.eval₂_add, a, b]
  | mul_X _ i a =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, a]
    rcases i with _ | i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem v280524 [Infinite k] (φ : MvPolynomial κ k →ₐ[k] A) (S : Submodule k (MvPolynomial κ k)) {r : ℕ}
    (rel : ∀ l : Fin (r + 1) → S, ∃ n, ∃ Q : MvPolynomial (Fin (r + 1)) k, Q ≠ 0 ∧ Q.IsHomogeneous n ∧
      aeval (fun i => φ (l i)) Q = 0) (n : ℕ) (l : Fin (r + n) → S) :
    ∃ μ : Fin r → S, ∀ i, IsIntegral (aeval (R := k) fun i => φ (μ i)).range (φ (l i)) := by
  induction n with
  | zero => exact ⟨l, fun i => isIntegral_algebraMap
      (x := (⟨φ (l i), X i, aeval_X _ _⟩ : (aeval (R := k) fun i => φ (l i)).range))⟩
  | succ n ih =>
    have le : r + 1 ≤ r + n + 1 := by omega
    obtain ⟨d, Q, q0, w087246, w105579⟩ := rel fun i => l (Fin.castLE le i)
    have h1 := w087246.rename_isHomogeneous (f := Fin.castLE le)
    obtain ⟨v, v1, v2⟩ := w992329 h1
      ((map_ne_zero_iff _ (rename_injective _ (Fin.castLE_injective le))).2 q0) (0 : Fin (r + n + 1))
    obtain ⟨μ, hμ⟩ := ih fun i => l i.succ - v i.succ • l (0 : Fin (r + n + 1))
    have hz : ∀ i : Fin (r + n + 1), IsIntegral (aeval (R := k) fun i => φ (μ i)).range
        (φ (l i) - v i • φ (l (0 : Fin (r + n + 1)))) := fun i => by
      induction i using Fin.cases with
      | zero => rw [v1, one_smul, sub_self]; exact isIntegral_zero
      | succ i => simpa using hμ i
    have := w211030 _ h1 v2 (z := fun i => φ (l i)) (by rw [aeval_rename]; exact w105579) hz
    exact ⟨μ, fun i => by simpa using (hz i).add (this.smul (v i))⟩

theorem w802042 [IsDomain A] {ι : Type} [Fintype ι] [Fintype σ] (hc : Fintype.card σ = Fintype.card ι) {t : ι → A}
    (ht : AlgebraicIndependent k t) {z : σ → A} (h : ∀ i, IsIntegral (aeval (R := k) z).range (t i)) :
    AlgebraicIndependent k z := by
  let M := AlgebraicIndependent.matroid k A
  have hj : M.Indep (Set.range t) := ht.coe_range
  have e : M.eRk (Set.range t) ≤ M.eRk (Set.range z) := by
    rw [← M.eRk_closure_eq (Set.range z)]
    refine M.eRk_mono ?_
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, Algebra.adjoin_range_eq_range_aeval]
    exact (h i).isAlgebraic
  rw [hj.eRk_eq_encard, ht.injective.encard_range, ENat.card_eq_coe_fintype_card, ← hc] at e
  have c : (z '' Set.univ).encard ≤ Fintype.card σ := (Set.encard_image_le _ _).trans (by simp)
  rw [Set.image_univ] at c
  have e2 := M.eRk_le_encard (Set.range z)
  refine (algebraicIndependent_subtype_range (Set.injOn_univ.1 (Set.finite_univ.injOn_of_encard_image_eq ?_))).1
    ((Matroid.indep_iff_eRk_eq_encard_of_finite (M := M) (Set.finite_range z)).2 (le_antisymm e2 (c.trans e)))
  rw [Set.image_univ, le_antisymm c (e.trans e2)]; simp

theorem w249050 [Infinite k] [Fintype κ] [IsDomain A] (ξ : κ → A) {w : ℕ} (j : Option (Fin w) → κ) (h0 : ξ (j none) = 1)
    (hi : ∀ P : MvPolynomial (Fin w) k, aeval (fun i => ξ (j (some i))) P = 0 → P = 0) {b : ℕ} (hb : 0 < b)
    (hr : ∀ a, ∃ e ≤ b, ∃ P : MvPolynomial (Option (Option (Fin w))) k, P ≠ 0 ∧ P.IsHomogeneous e ∧
      aeval (fun o => ξ (o.elim a j)) P = 0) {y : κ → k} (w253539 : y ≠ 0) {f : MvPolynomial κ k} {d : ℕ}
    (hf : f.IsHomogeneous d) (w085608 : aeval ξ f = 0) (w971534 : aeval y f ≠ 0) :
    ∃ n ≤ (w + 1 + 1) * (b ^ Fintype.card κ * ((w + 1 + 1) * ((w + 1 + 1) * 1) * (Fintype.card κ * b) + 1) ^ (w + 1)),
      ∃ f' : MvPolynomial κ k, f'.IsHomogeneous n ∧ aeval ξ f' = 0 ∧ aeval y f' ≠ 0 := by
  classical
  obtain ⟨w005195, hξ⟩ : ∃ w005195 : κ → Polynomial A, w005195 = fun c => Polynomial.X * Polynomial.C (ξ c) := ⟨_, rfl⟩
  have lin : ∀ l : MvPolynomial κ k, l.IsHomogeneous 1 → aeval w005195 l = Polynomial.X * Polynomial.C (aeval ξ l) :=
    fun l hl => by rw [hξ, w356566 hl, pow_one]
  have hi' : ∀ P : MvPolynomial (Option (Fin w)) k, aeval (w005195 ∘ j) P = 0 → P = 0 := fun P h => by_contra fun c => by
    obtain ⟨n, -, c⟩ := w493493 (AddMonoidHom.id _) c
    obtain ⟨v, v1, v2⟩ := w992329 (homogeneousComponent_isHomogeneous n P) c none
    have := hi (aeval (fun o => o.elim 1 X) (homogeneousComponent n P)) (by
      rw [comp_aeval_apply, ← w429538 (z := ξ ∘ j) (hξ ▸ h) n]
      congr 2; ext (_ | i) <;> simp [h0])
    refine v2 (Eq.trans ?_ ((congrArg (aeval fun i => v (some i)) this).trans (map_zero _)))
    rw [comp_aeval_apply]
    congr 2; ext (_ | i) <;> simp [v1]
  have w779923 := w681898.w609506 (RingHom.ker_isPrime _) j hi' hb fun a => by
    obtain ⟨e, e1, P, p0, p1, p2⟩ := hr a
    refine ⟨P, p0, p1.totalDegree_le.trans e1, ?_⟩
    have := w356566 p1 fun o => ξ (o.elim a j)
    rw [p2, map_zero, mul_zero] at this
    rw [← this, hξ]; congr 2; ext1 o; cases o <;> rfl
  rw [Fintype.card_option, Fintype.card_fin] at w779923
  have w020806 : ∀ l : MvPolynomial κ k, l.IsHomogeneous 1 → w681898.w297251 k w005195 1 (aeval w005195 l) := fun l hl =>
    ⟨1, w681898.w444818.2 ⟨1, by simp, map_one _⟩, one_mem _, w681898.w444818.2 ⟨l, hl.totalDegree_le, (one_mul _).symm⟩⟩
  let S := homogeneousSubmodule κ k 1 ⊓ LinearMap.ker (aeval (R := k) y).toLinearMap
  obtain ⟨c₁, hc⟩ := Function.ne_iff.1 w253539
  obtain ⟨s, s1, s2⟩ : ∃ s : MvPolynomial κ k, s.IsHomogeneous 1 ∧ aeval y s = 1 :=
    ⟨C (y c₁)⁻¹ * X c₁, isHomogeneous_C_mul_X _ _, by simpa using inv_mul_cancel₀ hc⟩
  let η : κ → S := fun c => ⟨X c - y c • s, sub_mem (isHomogeneous_X k c) (Submodule.smul_mem _ _ s1), by
    show aeval y _ = 0
    rw [map_sub, map_smul, s2, aeval_X, smul_eq_mul, mul_one, sub_self]⟩
  obtain ⟨μ, hμ⟩ := v280524 (aeval w005195) S (r := w + 1) (fun l => by
    obtain ⟨P, p0, -, p2⟩ := w681898.w424925 w779923 (Fintype.card_fin _) fun i => w020806 _ (l i).2.1
    obtain ⟨n, -, c⟩ := w493493 (AddMonoidHom.id _) p0
    simp only [fun i => lin _ (l i).2.1] at p2 ⊢
    exact ⟨n, homogeneousComponent n P, c, homogeneousComponent_isHomogeneous n P, by
      rw [w356566 (homogeneousComponent_isHomogeneous n P), w429538 p2, map_zero, mul_zero]⟩)
    _ (Fin.append 0 (η ∘ (Fintype.equivFin κ).symm))
  have hz : ∀ c, IsIntegral (aeval (R := k) fun i => aeval w005195 (μ i).1).range (w005195 c - y c • aeval w005195 s) := fun c => by
    simpa [η] using hμ (Fin.natAdd _ (Fintype.equivFin κ c))
  have hs := w211030 _ hf w971534 (by rw [hξ, w356566 hf, w085608, map_zero, mul_zero]) hz
  have ind := w802042 (z := fun i => aeval w005195 (μ i).1) (by simp) (algebraicIndependent_iff.2 hi') fun i => by
    simpa using (hz (j i)).add (hs.smul (y (j i)))
  let L : Option (Fin (w + 1)) → MvPolynomial κ k := fun o => o.elim s fun i => (μ i).1
  have hL : ∀ o, (L o).IsHomogeneous 1 := by rintro (_ | i); exacts [s1, (μ i).2.1]
  obtain ⟨P, p0, p1, p2⟩ := w681898.w424925 w779923 (σ := Option (Fin (w + 1))) (by simp) fun o => w020806 _ (hL o)
  obtain ⟨G, -, hG⟩ := v715206.w457511 (RingHom.ker (aeval (R := k) fun o => aeval w005195 (L o))) (RingHom.ker_isPrime _)
    (fun e => p0 (Ideal.mem_bot.1 (e ▸ p2))) none fun Q hQ c => by
      obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range Q some (Option.some_injective _) (by
        rintro (_ | i) h; exacts [(c h).elim, ⟨i, rfl⟩])
      rw [RingHom.mem_ker, aeval_rename] at hQ
      rw [algebraicIndependent_iff.1 ind Q hQ, map_zero]
  obtain ⟨q, w087246, w105579⟩ := hs
  obtain ⟨q, rfl, -, w358612⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts q).2
    (Polynomial.map_surjective (aeval (R := k) fun i => aeval w005195 (μ i).1).rangeRestrict.toRingHom
      (AlgHom.rangeRestrict_surjective _) q)) w087246
  obtain ⟨H, hH⟩ := (hG ((optionEquivLeft k _).symm q)).1 (by
    have := w788286 (aeval w005195 s) (fun i => aeval w005195 (μ i).1) ((optionEquivLeft k _).symm q)
    rw [AlgEquiv.apply_symm_apply] at this
    rw [Polynomial.eval₂_map] at w105579
    rw [RingHom.mem_ker, ← this.trans w105579]; congr 2; ext1 o; cases o <;> rfl)
  obtain ⟨t, ht⟩ := not_forall.1 fun c =>
    (w358612.map (aeval (R := k) fun _ => (0 : k)).toRingHom).ne_zero (Polynomial.funext (q := 0) c)
  rw [Polynomial.eval_map, Polynomial.eval_zero, ← (optionEquivLeft k _).apply_symm_apply q, ← w788286, hH, map_mul] at ht
  obtain ⟨n, n1, w570428⟩ := w493493 (aeval (R := k) fun o : Option (Fin (w + 1)) => o.elim t fun _ => (0 : k)).toRingHom.toAddMonoidHom
    (left_ne_zero_of_mul ht)
  have w586492 : aeval (R := k) (fun o => aeval w005195 (L o)) G = 0 := (hG G).2 dvd_rfl
  simp only [fun o => lin _ (hL o)] at w586492
  refine ⟨n, n1.trans ((totalDegree_le_of_dvd_of_isDomain ((hG P).1 p2) p0).trans p1),
    aeval L (homogeneousComponent n G), by simpa using (homogeneousComponent_isHomogeneous n G).aeval L hL,
    by rw [comp_aeval_apply, w429538 w586492], fun c => w570428 ?_⟩
  rw [comp_aeval_apply] at c
  have := w835049 (homogeneousComponent_isHomogeneous n G) t fun o => aeval y (L o)
  rw [c, mul_zero] at this
  refine Eq.trans ?_ this
  show aeval _ _ = _
  congr 2; ext (_ | i)
  · exact ((congrArg (t * ·) s2).trans (mul_one t)).symm
  · exact ((congrArg (t * ·) (μ i).2.2).trans (mul_zero t)).symm

end w299695.X

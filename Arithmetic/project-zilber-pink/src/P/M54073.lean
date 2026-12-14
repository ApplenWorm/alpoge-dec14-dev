import P.M76023

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w209888.v511044
open MvPolynomial
open scoped Polynomial

theorem w768924 {F : Type} [CommRing F] [IsDomain F] [Algebra ℂ F] {a b : ℕ} {x : Fin a → F} {y : Fin b → F}
    (hx : AlgebraicIndependent ℂ x) (h : ∀ i, (aeval (R := ℂ) y).toRingHom.IsIntegralElem (x i)) : a ≤ b := by
  have := (AlgebraicIndependent.matroid_indep_iff.2 hx.to_subtype_range).encard_le_eRk_of_subset
    (X := (AlgebraicIndependent.matroid ℂ F).closure (Set.range y)) (Set.range_subset_iff.2 fun i => by
      rw [AlgebraicIndependent.matroid_closure_eq, Algebra.adjoin_range_eq_range_aeval]
      obtain ⟨p, m, e⟩ := h i
      exact IsIntegral.isAlgebraic ⟨p.map (aeval (R := ℂ) y).rangeRestrict.toRingHom, m.map _, (Polynomial.eval₂_map _ _ _).trans e⟩)
  rw [Matroid.eRk_closure_eq, ← Set.image_univ, hx.injective.encard_image, ← Set.image_univ] at this
  simpa [Set.encard_univ] using this.trans ((Matroid.eRk_le_encard _ _).trans (Set.encard_image_le _ _))
section
variable {σ K R : Type} [CommRing K] [CommRing R] [Algebra K R] {P : MvPolynomial σ K} {d : ℕ}
theorem w942729 (h : P.IsHomogeneous d) (ξ : σ → R) (c : R) : aeval (fun i => ξ i * c) P = aeval ξ P * c ^ d := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m a => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
  rw [← not_not.1 (mt h.coeff_eq_zero (mem_support_iff.1 a))]; rfl
theorem co (ξ : σ → R) (P : MvPolynomial σ K) (d : ℕ) :
    (aeval (fun i => Polynomial.C (ξ i) * Polynomial.X) P).coeff d = aeval ξ (homogeneousComponent d P) := by
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum]
  simp only [w942729 (homogeneousComponent_isHomogeneous _ _), show ∀ Q, aeval (fun i => Polynomial.C (ξ i)) Q = Polynomial.C (aeval ξ Q)
    from fun Q : MvPolynomial σ K => (comp_aeval_apply ξ Polynomial.CAlgHom Q).symm, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with h
  exacts [rfl, by rw [homogeneousComponent_eq_zero _ _ (by simpa using h), map_zero]]
end
variable {A ι : Type} {𝓕 : ℕ → Set (A → ℂ)} {Z : Set A} {V : Set (A → ℂ)} {m m' w k c : ℕ}
theorem w450358 (h : w112245 V Z m) (h' : v594145 V Z m') : m ≤ m' := not_lt.1 fun l => by
  obtain ⟨f, a, b⟩ := h
  obtain ⟨c, c0, e⟩ := h' (f ∘ Fin.castLE l) fun _ => a _
  have := (Fintype.linearIndependent_iff.2 fun g z => congrFun (b g fun y m => (Finset.sum_apply (⟨y, m⟩ : Z) _ _).symm.trans
    (congrFun z _)) : LinearIndependent ℂ fun i (y : Z) => f i y).comp _ (Fin.castLE_injective l)
  exact c0 (funext (Fintype.linearIndependent_iff.1 this c (funext fun y => (Finset.sum_apply y _ _).trans (e y y.2))))
theorem ev (π : ι → A → ℂ) (P : MvPolynomial ι ℂ) (y : A) : aeval π P y = eval (fun i => π i y) P :=
  comp_aeval_apply π (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
variable (G : w265480 𝓕)
def v121055 (k : ℕ) : Submodule ℂ (A → ℂ) :=
  ⟨⟨⟨𝓕 k, fun a b => G.add k _ a _ b⟩, G.zero k⟩, fun c _ h => zero_add k ▸ G.mul 0 k _ (G.w220534 c) _ h⟩
include G
theorem w857491 {f : A → ℂ} (h : f ∈ 𝓕 w) (n : ℕ) : f ^ n ∈ 𝓕 (w * n) := by
  induction n with
  | zero => exact G.w220534 1
  | succ n ih => rw [pow_succ]; exact G.mul _ _ _ ih _ h
theorem v509008 {π : ι → A → ℂ} (h : ∀ i, π i ∈ 𝓕 w) {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) : aeval π P ∈ 𝓕 (w * k) := by
  rw [aeval_def, eval₂_eq]
  refine (v121055 G _).sum_mem fun m a => (v121055 G _).smul_mem (P.coeff m) ?_
  rw [← not_not.1 (mt hP.coeff_eq_zero (mem_support_iff.1 a)), Finsupp.degree_apply]
  induction m.support using Finset.cons_induction with
  | empty => exact G.w220534 1
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, mul_add]; exact G.mul _ _ _ (w857491 G (h i) _) _ ih
theorem w787654 {n N : ℕ} {π : Fin (n + 1) → A → ℂ} (h : ∀ i, π i ∈ 𝓕 w) {g : Fin N → A → ℂ} (hg : ∀ i, g i ∈ 𝓕 c)
    (l : ∀ a : Fin N → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (a i).IsHomogeneous k) →
      (∀ y ∈ Z, (∑ i, aeval π (a i) * g i) y = 0) → a = 0) : w112245 (𝓕 (w * k + c)) Z (N * (k + n).choose n) := by
  obtain ⟨ν, n1, w570428⟩ : ∃ ν : Fin ((k + n).choose n) → Fin (n + 1) →₀ ℕ, ν.Injective ∧ ∀ j, (ν j).degree = k := by
    have e := (Finset.equivFinOfCardEq ((Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin (n + 1)))) k).trans
      (show _ = (k + n).choose n by rw [Finset.card_fin, add_right_comm, Nat.add_sub_cancel, add_comm, Nat.choose_symm_add]))).symm
    exact ⟨fun j => e j, Subtype.val_injective.comp e.injective, fun j =>
      (Finsupp.degree_eq_sum _).trans (Finset.mem_finsuppAntidiag.1 (e j).2).1⟩
  refine ⟨fun p => aeval π (monomial (ν p.modNat) (1 : ℂ)) * g p.divNat, fun p =>
    G.mul _ _ _ (v509008 G h (isHomogeneous_monomial _ (w570428 _))) _ (hg _), fun a z => funext fun p => ?_⟩
  have := l (fun i => ∑ j, a (finProdFinEquiv (i, j)) • monomial (ν j) 1) (fun i => (homogeneousSubmodule _ ℂ k).sum_mem fun j _ =>
    Submodule.smul_mem _ _ (isHomogeneous_monomial _ (w570428 j))) fun y m => .trans (by
      have e := fun q => finProdFinEquiv_symm_apply (finProdFinEquiv q) ▸ (finProdFinEquiv (m := N)
        (n := (k + n).choose n)).symm_apply_apply q
      simp only [Prod.ext_iff] at e
      simp only [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, map_sum, map_smul, Finset.sum_mul, Finset.sum_apply,
        smul_mul_assoc, Pi.smul_apply, smul_eq_mul, (e _).1, (e _).2]) (z y m)
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simpa [coeff_sum, coeff_monomial, n1.eq_iff] using congrArg (·.coeff (ν j)) (congrFun this i)

end w581521.w209888.v511044

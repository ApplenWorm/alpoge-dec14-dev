import Mathlib

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section
open MvPolynomial
namespace w675311.W.w352017
variable {A L ι : Type} [CommRing A] [Field L] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem w947723 (p q : MvPolynomial ι A) (α : ι →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp

theorem v113546 (G : ι → A) (δ : A →+ A) (h : ∀ a b, δ (a * b) = a * δ b + b * δ a) (H : MvPolynomial ι A) :
    ∃ H₁ : MvPolynomial ι A, (∀ α, H₁.coeff α = δ (H.coeff α)) ∧ δ (eval G H) = eval G H₁ + ∑ k, eval G (pderiv k H) * δ (G k) := by
  induction H using MvPolynomial.induction_on with
  | C a => exact ⟨C (δ a), fun α => by simp only [coeff_C, apply_ite δ, map_zero], by simp⟩
  | add p q hp hq =>
    obtain ⟨p₁, a, b⟩ := hp
    obtain ⟨q₁, a', b'⟩ := hq
    refine ⟨p₁ + q₁, fun α => by simp only [w947723, map_add, a, a'], ?_⟩
    simp only [map_add, b, b', add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p k hp =>
    obtain ⟨p₁, a, b⟩ := hp
    refine ⟨p₁ * X k, fun α => by simp only [coeff_mul_X', apply_ite δ, map_zero, a], ?_⟩
    have e : ∑ i, eval G (pderiv i (X k : MvPolynomial ι A)) * δ (G i) = δ (G k) := by
      rw [Finset.sum_eq_single k (fun s _ n => by rw [pderiv_X_of_ne n.symm, map_zero, zero_mul]) (by simp), pderiv_X_self, map_one, one_mul]
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, e]
    rw [h, b]
    ring

theorem low [CharZero L] (G : ι → A) (φ : A →+* L) (h0 : ∀ k, φ (G k) = 0) (δ : ι → A →+ A) (h : ∀ j a b, δ j (a * b) = a * δ j b + b * δ j a) (Δ : A) (hΔ : φ Δ ≠ 0)
    (hδ : ∀ j k, δ j (G k) = if k = j then Δ else 0) (r : ℕ) : ∀ H : MvPolynomial ι A, eval G H = 0 → (∀ α : ι →₀ ℕ, α.degree < r → H.coeff α = 0) →
      ∀ α : ι →₀ ℕ, α.degree = r → φ (H.coeff α) = 0 := by
  induction r with
  | zero =>
    intro H e _ α a
    have : φ.comp (eval G) = φ.comp constantCoeff := ringHom_ext (by simp) (by simp [h0])
    rw [(Finsupp.degree_eq_zero_iff α).1 a, ← map_zero φ, ← e]
    exact (RingHom.congr_fun this H).symm
  | succ r ih =>
    intro H e l α a
    obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
      by_contra n
      rw [show α = 0 from Finsupp.ext fun j => not_not.1 fun q => n ⟨j, q⟩, map_zero] at a
      omega
    obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single j 1 := ⟨α - Finsupp.single j 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hj))).symm⟩
    obtain ⟨H₁, c, d⟩ := v113546 G (δ j) (h j) H
    have dg : ∀ β : ι →₀ ℕ, (β + Finsupp.single j 1).degree = β.degree + 1 := fun β => by rw [map_add, Finsupp.degree_single]
    rw [dg] at a
    have := ih (H₁ + C Δ * pderiv j H) (by
      simp only [e, map_zero, hδ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at d
      rw [map_add, map_mul, eval_C, mul_comm, ← d]) (fun γ g => by
      rw [w947723, c, coeff_C_mul, coeff_pderiv, l γ (by omega), l _ (by rw [dg]; omega), map_zero, zero_mul, mul_zero, add_zero]) β (by omega)
    rw [w947723, c, coeff_C_mul, coeff_pderiv, l β (by omega), map_zero, zero_add, map_mul, map_mul, map_add φ, map_natCast, map_one φ] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hΔ)).resolve_right (Nat.cast_add_one_ne_zero _)

theorem w361913 {F κ : Type} [Field F] [Fintype κ] (v : κ → MvPolynomial ι F) (E : ℕ) (h : ∀ k, (v k).totalDegree ≤ E) (l : LinearIndependent F v) :
    Fintype.card κ ≤ (E + 1) ^ Fintype.card ι := by
  classical
  let w : (ι → Fin (E + 1)) → MvPolynomial ι F := fun β => monomial (Finsupp.equivFunOnFinite.symm fun j => β j) 1
  refine (linearIndependent_le_span_aux' v l (Set.range w) ?_).trans ((Fintype.card_range_le w).trans_eq (by simp))
  rintro _ ⟨k, rfl⟩
  rw [(v k).as_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have : monomial m ((v k).coeff m) = (v k).coeff m • w fun j => ⟨m j, Nat.lt_succ_of_le ((monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree _ j).trans (h k)))⟩ := by
    simp [w, smul_monomial]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem v044035 {F : Type} [Field F] [CharZero F] [Algebra F L] (σ : ℕ) (c : Fintype.card ι ≤ σ) (G : ι → MvPolynomial ι F) (x : ι → L) (t : MvPolynomial ι F)
    (hG : ∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) (hΔ : aeval x (Matrix.of fun i j => pderiv j (G i)).det ≠ 0) (ht : t.totalDegree ≤ 1) :
    ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ (σ * σ + 1) ^ σ ∧ Polynomial.aeval (aeval x t) χ = 0 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have hM : (σ * σ + 1) ^ Fintype.card ι ≤ (σ * σ + 1) ^ σ := Nat.pow_le_pow_right (Nat.succ_pos _) c
  generalize (σ * σ + 1) ^ σ = M at hM ⊢
  obtain ⟨a, z, q, hq⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent F fun p : (ι → Fin (M + 1)) × Fin (M + 1) => t ^ (p.2 : ℕ) * ∏ i, G i ^ (p.1 i : ℕ) => by
    have := w361913 _ (M * 1 + σ * (M * σ)) (fun p => (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul p.2.is_le ht))
      ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul (p.1 i).is_le (hG i).1)).trans
        (Nat.mul_le_mul_right _ c))))) l
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
    have := this.trans (Nat.pow_le_pow_left (show _ ≤ (M + 1) * (σ * σ + 1) by nlinarith [Nat.zero_le (σ * σ)]) _)
    rw [mul_pow] at this
    have := Nat.le_of_mul_le_mul_left this (by positivity)
    omega
  let χ : (ι → Fin (M + 1)) → Polynomial F := fun α => ∑ j : Fin (M + 1), Polynomial.monomial j (a (α, j))
  let e : (ι → Fin (M + 1)) → ι →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun i => α i
  have inj : ∀ α β, e α = e β ↔ α = β := fun α β => ⟨fun w => _root_.funext fun i => Fin.ext (DFunLike.congr_fun w i), congrArg e⟩
  obtain ⟨α, h1, h2⟩ := Finset.exists_min_image (Finset.univ.filter fun α => χ α ≠ 0) (fun α => (e α).degree) ⟨q.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun n => hq (by
    simpa [χ, Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · q.2) n)⟩⟩
  refine ⟨χ α, (Finset.mem_filter.1 h1).2, Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_monomial_le _).trans j.is_le, ?_⟩
  let J : Matrix ι ι (MvPolynomial ι F) := Matrix.of fun i j => pderiv j (G i)
  have := low G (aeval x : _ →ₐ[F] L).toRingHom (fun k => (hG k).2)
    (fun j => AddMonoidHom.mk' (fun b => ∑ i, pderiv i b * J.adjugate i j) fun b b' => by simp only [map_add, add_mul, Finset.sum_add_distrib])
    (fun j b b' => by simp only [AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]) J.det hΔ
    (fun j k => (congrFun₂ J.mul_adjugate k j).trans (by simp [Matrix.one_apply])) _ (∑ β, monomial (e β) (Polynomial.aeval t (χ β))) (by
      rw [← z, Fintype.sum_prod_type, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [eval_monomial, Finsupp.prod_pow, e, χ, Finsupp.equivFunOnFinite_symm_apply_apply, map_sum, Polynomial.aeval_monomial, Finset.sum_mul, Algebra.smul_def, mul_assoc])
    (fun γ g => by
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [coeff_monomial]
      split_ifs with w
      · rw [show χ β = 0 from not_not.1 fun n => g.not_ge (w ▸ h2 β (Finset.mem_filter.2 ⟨Finset.mem_univ _, n⟩)), map_zero]
      · rfl) (e α) rfl
  simp only [coeff_sum, coeff_monomial, inj, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  exact (Polynomial.aeval_algHom_apply (aeval x : _ →ₐ[F] L) t (χ α)).trans this
end w675311.W.w352017

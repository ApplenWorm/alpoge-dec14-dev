import P.M85682
set_option autoImplicit false

open MvPolynomial

namespace w675311.E.w478572
variable {k σ : Type} [Field k] [Fintype σ] {d : ℕ} (hd : (d.factorial : k) ≠ 0)
include hd

theorem v665726 {P : MvPolynomial σ k} (h : ∀ α ∈ P.support, ∀ q, α q ≤ d)
    (e : ∀ z : σ → Fin (d + 1), eval (fun q => ((z q : ℕ) : k)) P = 0) : P = 0 := by
  classical
  have lt : ∀ a b : Fin (d + 1), a < b → ((a : ℕ) : k) ≠ (b : ℕ) := fun a b l q => by
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (m := b - a) (n := d) (Nat.sub_pos_of_lt l) (by omega)
    rw [hc, Nat.cast_mul, Nat.cast_sub l.le, q, sub_self, zero_mul] at hd
    exact hd rfl
  have inj : Function.Injective fun a : Fin (d + 1) => ((a : ℕ) : k) := fun a b q =>
    le_antisymm (not_lt.1 fun l => lt b a l q.symm) (not_lt.1 fun l => lt a b l q)
  refine eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ.image fun a : Fin (d + 1) => ((a : ℕ) : k))
    (fun q => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, Nat.lt_succ_iff, degreeOf_le_iff]
    exact fun α m => h α m q
  · choose z _ hz using fun q => Finset.mem_image.1 (hx q)
    rw [← e z, _root_.funext hz]

theorem v814383 [DecidableEq σ] {M ι : Type} [AddCommGroup M] [Module k M] (T : Finset ι) (u : ι → M) (t : ι → σ →₀ ℕ)
    (h : ∀ α ∈ T, ∀ q, t α q ≤ d) (β : σ →₀ ℕ) {W : Submodule k M}
    (hW : ∀ z : σ → Fin (d + 1), ∑ α ∈ T, (∏ q, ((z q : ℕ) : k) ^ t α q) • u α ∈ W) :
    ∑ α ∈ T, (if t α = β then u α else 0) ∈ W := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun φ hφ => ?_
  have := v665726 hd (P := ∑ α ∈ T, monomial (t α) (φ (u α))) (fun γ m q => by
    obtain ⟨α, a, b⟩ := Finset.mem_biUnion.1 (support_sum m)
    rw [Finset.mem_singleton.1 (support_monomial_subset b)]
    exact h α a q) fun z => by
      rw [← (Submodule.mem_dualAnnihilator φ).1 hφ _ (hW z), map_sum, map_sum]
      exact Finset.sum_congr rfl fun α _ => by
        rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_smul, smul_eq_mul, mul_comm]
  have c : _ = (0 : k) := congrArg (fun P : MvPolynomial σ k => P.coeff β) this
  simp only [coeff_sum, coeff_monomial] at c
  rw [map_sum, ← c]
  exact Finset.sum_congr rfl fun α _ => by rw [apply_ite φ, map_zero]

omit hd in
theorem le {s N : ℕ} {F : w572068 s N k} (h : w294144 d F) : ∀ α ∈ F.support, ∀ q, α q ≤ d := fun α m q =>
  (Finset.single_le_sum (f := fun i => α (q.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2)).trans_eq
    ((Finset.mem_filter.1 (h m)).2 q.1)

theorem v509008 {s N : ℕ} {F : w572068 s N k} (h : w294144 d F) (β : v167553 s N d) {W : Submodule k (v288669 N k)}
    (hW : ∀ z : v973332 s N → Fin (d + 1),
      aeval (fun q : v973332 s N => if q.1 = 0 then X q.2 else C ((z q : ℕ) : k)) F ∈ W) : w553143 d F β ∈ W := by
  have := v814383 hd F.support (fun α => (C (F.coeff α) * ∏ i, X i ^ α (0, i) : v288669 N k))
    (fun α => Finsupp.equivFunOnFinite.symm fun q : Fin s × Fin N => α (q.1.succ, q.2))
    (fun α m q => le h α m _) β.1 (W := W) fun z => by
      refine Eq.mpr (congrArg (· ∈ W) ?_) (hW fun q => Fin.cases 0 (fun l => z (l, q.2)) q.1)
      rw [aeval_def, eval₂_eq']
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [smul_eq_C_mul, mul_comm, mul_assoc, Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_succ]
      simp only [map_prod, map_pow, Fin.succ_ne_zero, if_true, if_false]
      rfl
  refine Eq.mpr (congrArg (· ∈ W) ?_) this
  rw [w553143, eval₂_eq', coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← coeff_monomial, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [Fintype.prod_prod_type, Fin.prod_univ_succ, mul_assoc]

end w675311.E.w478572

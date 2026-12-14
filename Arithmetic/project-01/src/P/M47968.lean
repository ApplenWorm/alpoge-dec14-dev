import Mathlib
set_option autoImplicit false

namespace w858682.w488568
open MvPolynomial Set
open Fintype (card)
variable {k A L ι σ τ κ : Type} [Field k] [CommRing A] [Algebra k A] [Field L] [Algebra k L] {V : ℕ → Submodule k A} {e e' D G : ℕ} {z c : A}

def v522024 (V : ℕ → Submodule k A) (e : ℕ) : Submodule k A where
  carrier := {z | ∀ N, ∀ v ∈ V N, z * v ∈ V (N + e)}
  add_mem' h h' N v m := add_mul _ _ v ▸ add_mem (h N v m) (h' N v m)
  zero_mem' _ v _ := (zero_mul v).symm ▸ zero_mem _
  smul_mem' a z h N v m := (smul_mul_assoc a z v).symm ▸ Submodule.smul_mem _ a (h N v m)
theorem v330998 (h : z ∈ v522024 V e) (h' : c ∈ v522024 V e') : z * c ∈ v522024 V (e + e') := fun N v m => by
  rw [mul_assoc, add_comm e, ← add_assoc]; exact h _ _ (h' _ _ m)
theorem w837569 {s : Finset ι} {f : ι → A} {d : ι → ℕ} (h : ∀ i ∈ s, f i ∈ v522024 V (d i)) : ∏ i ∈ s, f i ∈ v522024 V (∑ i ∈ s, d i) := by
  induction s using Finset.cons_induction with
  | empty => exact fun N v m => by simpa using m
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact v330998 (h a (by simp)) (ih fun i m => h i (by simp [m]))
theorem v627896 (h : z ∈ v522024 V e) (n : ℕ) : z ^ n ∈ v522024 V (n * e) := by simpa using w837569 (s := Finset.range n) fun _ _ => h
theorem w029463 {x : ι → A} (h : c ∈ v522024 V e) (h' : ∀ i, c * x i ∈ v522024 V e) {p : MvPolynomial ι k} (d : p.totalDegree ≤ D) :
    c ^ D * aeval x p ∈ v522024 V (D * e) := by
  rw [p.as_sum, map_sum, Finset.mul_sum]
  refine sum_mem fun α m => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((le_totalDegree m).trans d)
  have := (v522024 V _).smul_mem (p.coeff α) (v330998 (w837569 (s := α.support) fun i _ => v627896 (h' i) (α i)) (v627896 h r))
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, ← add_mul, Algebra.smul_def] at this
  rw [aeval_monomial, pow_add, Finsupp.prod, Finsupp.sum]
  convert this using 1
  ring
theorem w166255 {f : σ → MvPolynomial ι k} (h : ∀ i, (f i).totalDegree ≤ e) (p : MvPolynomial σ k) :
    (aeval f p).totalDegree ≤ p.totalDegree * e := by
  have o : ∀ q : MvPolynomial ι k, q.totalDegree ≤ e → q ∈ v522024 (restrictTotalDegree ι k) e := fun q d N v m => by
    rw [mem_restrictTotalDegree] at *
    exact (totalDegree_mul q v).trans (by omega)
  simpa [mem_restrictTotalDegree] using w029463 (o 1 (by simp)) (fun i => o _ (by rw [one_mul]; exact h i)) (p := p) le_rfl 0 1
    (by simp [mem_restrictTotalDegree])
def w488775 (G : ℕ) : ℕ := G * ((G ^ 6) ^ G + 1)
theorem v896483 [IsDomain A] [Fintype σ] [Fintype τ] [Fintype κ] {y : τ → A} {w : κ → A} (H : κ → Polynomial (MvPolynomial τ k))
    (h : ∀ l, (H l).natDegree ≤ G ∧ (∀ i, ((H l).coeff i).totalDegree ≤ G) ∧ aeval y (H l).leadingCoeff ≠ 0 ∧
      (H l).eval₂ (aeval y : _ →ₐ[k] A) (w l) = 0) (u : σ → MvPolynomial (τ ⊕ κ) k) (d : ∀ i, (u i).totalDegree ≤ G) (G2 : 2 ≤ G)
    (n : card τ + card κ ≤ G) (s : card τ < card σ) (s' : card σ ≤ G) :
    ∃ μ : MvPolynomial σ k, μ ≠ 0 ∧ μ.totalDegree ≤ w488775 G ∧ aeval (fun i => aeval (Sum.elim y w) (u i)) μ = 0 := by
  classical
  obtain ⟨f, w085608, f1⟩ : ∃ f : (τ ⊕ κ → ℕ) → A, f 0 = 1 ∧ ∀ β i j, f (β + Pi.single i j) = Sum.elim y w i ^ j * f β :=
    ⟨fun β => ∏ i, Sum.elim y w i ^ β i, by simp, fun β i j => by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Pi.single_apply, pow_ite, pow_zero, Finset.prod_ite_eq', Finset.mem_univ,
        ite_true, mul_comm]⟩
  let b (N : ℕ) : τ ⊕ κ → ℕ := Sum.elim (fun _ => N) fun _ => G
  let V (N : ℕ) := Submodule.span k (((Finset.Iic (b N)).image f : Finset A) : Set A)
  have v1 : ∀ {N β}, β ≤ b N → f β ∈ V N := fun m => Submodule.subset_span (Finset.mem_image_of_mem f (Finset.mem_Iic.2 m))
  have v2 : ∀ {z e}, (∀ N, ∀ β ≤ b N, z * f β ∈ V (N + e)) → z ∈ v522024 V e := fun {z e} q N =>
    (Submodule.span_le (p := (V (N + e)).comap (LinearMap.mulLeft k z))).2 fun _ m => by
      obtain ⟨β, o, rfl⟩ := Finset.mem_image.1 m
      exact q N β (Finset.mem_Iic.1 o)
  have w802905 : ∀ e, 1 ∈ v522024 V e := fun e => v2 fun N β m => (one_mul (f β)).symm ▸ v1 (m.trans (by rintro (i | i) <;> simp [b]))
  have w981868 : ∀ t, y t ∈ v522024 V 1 := fun t => v2 fun N β m => by
    rw [← pow_one (y t), ← Sum.elim_inl y w, ← f1]
    refine v1 fun i => ?_
    have := m i
    rcases i with i | i <;> simp [b, Pi.single_apply] at this ⊢ <;> [split_ifs <;> omega; exact this]
  have w751525 : ∀ l i, aeval y ((H l).coeff i) ∈ v522024 V G := fun l i => by
    simpa using w029463 (w802905 1) (fun t => (one_mul (y t)).symm ▸ w981868 t) ((h l).2.1 i)
  have w613618 : ∀ l, aeval y (H l).leadingCoeff * w l ∈ v522024 V G := fun l => v2 fun N β m => by
    have r : ∀ j ≤ G, w l ^ j * f (β - Pi.single (.inr l) (β (.inr l))) ∈ V N := fun j q => by
      rw [← Sum.elim_inr y w, ← f1]
      refine v1 fun i => ?_
      by_cases e : i = .inr l
      exacts [by simpa [e, b] using q, by simpa [e] using m i]
    rw [← tsub_add_cancel_of_le (show Pi.single (.inr l) (β (.inr l)) ≤ β from fun i => by by_cases e : i = .inr l <;> simp [e]), f1,
      Sum.elim_inr, mul_assoc, ← mul_assoc (w l), ← pow_succ']
    obtain q | q := (show β (.inr l) ≤ G from m _).lt_or_eq
    · exact w751525 l _ _ _ (r _ q)
    obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (h l).1
    have := (h l).2.2.2
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at this
    rw [show β (.inr l) + 1 = (H l).natDegree + (j + 1) by omega, pow_add, mul_assoc, ← mul_assoc]
    refine (congrArg (· * _) this).subst (motive := (· ∈ V _)) ?_
    simp only [neg_mul, Finset.sum_mul, mul_assoc, ← mul_assoc (w l ^ _), ← pow_add]
    exact neg_mem (sum_mem fun i m => w751525 l _ _ _ (r _ (by have := Finset.mem_range.1 m; omega)))
  have up : ∀ {z e}, z ∈ v522024 V e → e ≤ G * G + 1 → z ∈ v522024 V (G * G + 1) := fun {z e} q l => by
    simpa [Nat.add_sub_cancel' l] using v330998 q (w802905 (G * G + 1 - e))
  have w043592 : card κ * G ≤ G * G := Nat.mul_le_mul_right _ (by omega)
  have w138154 := w837569 (s := Finset.univ) fun l _ => w751525 l (H l).natDegree
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ] at w138154
  have key := fun p => w029463 (D := w488775 G * G) (x := Sum.elim y w) (p := p) (up w138154 (by omega)) (by
    rintro (t | l)
    · exact up (v330998 w138154 (w981868 t)) (by omega)
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_assoc]
      exact up (v330998 (w837569 fun l _ => w751525 l _) (w613618 l)) (by
        rw [Finset.sum_erase_add _ (fun _ => G) (Finset.mem_univ l), Finset.sum_const, smul_eq_mul, Finset.card_univ]; omega))
  by_contra! no
  have sp : range (basisMonomials σ k ∘ fun α : σ → Fin ((G ^ 6) ^ G + 1) => Finsupp.equivFunOnFinite.symm fun i => (α i).1) ⊆
      restrictTotalDegree σ k (w488775 G) := range_subset_iff.2 fun α => (mem_restrictTotalDegree _ _ _).2
    ((totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => (α i).2.le).trans (Nat.mul_le_mul_right _ s')))
  have := linearIndependent_le_span_aux' _ (((basisMonomials σ k).linearIndependent.comp _ fun α β q => funext fun i =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective q) i)).map (f := LinearMap.mulLeft k
      ((∏ l, aeval y ((H l).coeff (H l).natDegree)) ^ (w488775 G * G)) ∘ₗ (aeval fun i => aeval (Sum.elim y w) (u i)).toLinearMap)
      (Submodule.disjoint_def.2 fun p m q => by_contra fun o => no p o ((mem_restrictTotalDegree _ _ _).1 (Submodule.span_le.2 sp m))
        ((mul_eq_zero.1 q).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => (h l).2.2.1)))))
    ((Finset.Iic (b (w488775 G * G * (G * G + 1)))).image f : Finset A) (range_subset_iff.2 fun α => by
      have := key _ ((w166255 d _).trans (Nat.mul_le_mul_right _ ((mem_restrictTotalDegree _ _ _).1 (sp ⟨α, rfl⟩))))
        0 _ (v1 (β := 0) zero_le)
      rwa [comp_aeval_apply, w085608, mul_one, zero_add] at this)
  replace := this.trans ((Fintype.card_coe _).trans_le Finset.card_image_le)
  simp only [Fintype.card_fun, Fintype.card_fin, Pi.card_Iic, Nat.card_Iic, Fintype.prod_sum_type, b, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const, Finset.card_univ, w488775] at this
  have a0 : G * G * (G * G + 1) + 1 ≤ G ^ 6 := by
    have : 4 ≤ G * G := by nlinarith
    rw [show G ^ 6 = G * G * (G * G * (G * G)) by ring]; nlinarith
  have a' : G + 1 ≤ G ^ 6 := by nlinarith
  generalize G ^ 6 = a at *
  refine this.not_gt (lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (show _ ≤ (a ^ G + 1) * a by nlinarith [Nat.zero_le (a ^ G)]) _)
    (Nat.pow_le_pow_left a' _)) (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (Nat.succ_pos _) s)))
  rw [mul_pow, mul_assoc, ← pow_add, pow_succ]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) n)) (by positivity)

variable {s t : Set L} {x : L}
abbrev w123946 (k : Type) [Field k] [Algebra k L] (s : Set L) (x : L) : Prop := IsAlgebraic (Algebra.adjoin k s) x
theorem w288192 (h : x ∈ s) : w123946 k s x := isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin h⟩ : Algebra.adjoin k s)
theorem w436465 : w123946 k s x ↔ x ∈ (AlgebraicIndependent.matroid k L).closure s := by rw [AlgebraicIndependent.matroid_closure_eq]; rfl
theorem w251559 (h : ∀ x ∈ s, w123946 k t x) (h' : w123946 k s x) : w123946 k t x :=
  w436465.2 (Matroid.closure_subset_closure_of_subset_closure (fun x m => w436465.1 (h x m)) (w436465.1 h'))
theorem w788286 (x : A) (y : τ → A) (H : MvPolynomial (Option τ) k) :
    (optionEquivLeft k τ H).eval₂ (aeval y : _ →ₐ[k] A) x = aeval (fun o : Option τ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]; cases i <;> simp
theorem low [IsDomain A] {β : A} {t : τ → A} {μ : MvPolynomial (Option τ) k} (o : μ ≠ 0) (n : β ≠ 0)
    (h : aeval (fun o : Option τ => o.elim β t) μ = 0) :
    ∃ j, (optionEquivLeft k τ μ).coeff j ≠ 0 ∧ β ∣ aeval t ((optionEquivLeft k τ μ).coeff j) := by
  rw [← w788286] at h
  replace o := (map_ne_zero_iff _ (optionEquivLeft k τ).injective).2 o
  generalize optionEquivLeft k τ μ = q at *
  refine ⟨_, Polynomial.coeff_natTrailingDegree_ne_zero.2 o, ?_⟩
  obtain ⟨r, e⟩ := Polynomial.X_pow_dvd_iff.2 fun d => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := q)
  generalize q.natTrailingDegree = j at e
  subst e
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, ← r.X_mul_divX_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  rw [show Polynomial.coeff (Polynomial.X ^ j * r) j = r.coeff 0 from (congrArg _ (zero_add j).symm).trans (Polynomial.coeff_X_pow_mul r j 0)]
  exact ⟨_, (eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ n))).trans (mul_neg _ _).symm⟩
theorem v072991 (K : Type) [CommRing K] [Algebra K L] [FaithfulSMul K L] (u : σ → L) :
    ∃ S : Set σ, (AlgebraicIndependent K fun i : S => u i) ∧ ∀ i, IsAlgebraic (Algebra.adjoin K (u '' S)) (u i) := by
  obtain ⟨I, h⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis (range u) (subset_univ _)
  obtain ⟨i, m, h⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 h
  obtain ⟨S, rfl, j⟩ := exists_image_eq_injOn_of_subset_range m
  exact ⟨S, (algebraicIndependent_image j).2 i, fun l => h _ ⟨l, rfl⟩⟩
variable {y : τ → L} {u : σ → L}
theorem w844389 {P : MvPolynomial σ k} (h : P ≠ 0) (e : aeval u P = 0) : ∃ W, Prime W ∧ W ∣ P ∧ aeval u W = 0 := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ P i => exact ((i.map (aeval u)).ne_zero e).elim
  | h₃ P W o p ih =>
    rcases mul_eq_zero.1 ((map_mul _ _ _).symm.trans e) with e | e
    exacts [⟨W, p, dvd_mul_right _ _, e⟩, let ⟨V, a, b, c⟩ := ih o e; ⟨V, a, b.mul_left _, c⟩]
theorem w269440 (i : AlgebraicIndependent k y) {W R : MvPolynomial (Option τ) k} (p : Prime W)
    (h : aeval (fun o : Option τ => o.elim x y) W = 0) (h' : aeval (fun o : Option τ => o.elim x y) R = 0) : W ∣ R := by
  rw [← w788286] at h h'
  replace p := (MulEquiv.prime_iff (optionEquivLeft k τ)).2 p
  rw [← map_dvd_iff (optionEquivLeft k τ), ← AdjoinRoot.mk_eq_zero]
  generalize optionEquivLeft k τ W = q, optionEquivLeft k τ R = r at *
  have := AdjoinRoot.isDomain_of_prime p
  by_contra c
  obtain ⟨t, o, d⟩ := IsAlgebraic.exists_nonzero_dvd (R := MvPolynomial τ k) (AdjoinRoot.aeval_eq r ▸
    Algebra.adjoin_le (S := Subalgebra.algebraicClosure _ _) (by rintro _ rfl; exact ⟨q, p.ne_zero, by simp⟩)
      (Polynomial.aeval_mem_adjoin_singleton _ (AdjoinRoot.root q))) (mem_nonZeroDivisors_of_ne_zero c)
  have := map_dvd (AdjoinRoot.lift _ x h) d
  rw [AdjoinRoot.lift_mk, h', zero_dvd_iff, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of] at this
  exact o (algebraicIndependent_iff.1 i t this)
variable [Finite σ] [Finite τ]
theorem w361913 (i : AlgebraicIndependent k y) (h : ∀ l, w123946 k (range u) (y l)) : Nat.card τ ≤ Nat.card σ := by
  have := (AlgebraicIndependent.matroid_indep_iff.2 i.coe_range).encard_le_eRk_of_subset
    (X := (AlgebraicIndependent.matroid k L).closure (range u)) (by rintro _ ⟨l, rfl⟩; exact w436465.1 (h l))
  rw [Matroid.eRk_closure_eq, ← image_univ, ← image_univ, i.injective.injOn.encard_image] at this
  simpa [ENat.card_eq_coe_natCard] using this.trans ((Matroid.eRk_le_encard _ _).trans (encard_image_le _ _))
theorem w604298 (i : AlgebraicIndependent k y) (h : ¬ AlgebraicIndependent k u) : ∃ T : Set τ,
    (AlgebraicIndependent (Algebra.adjoin k (range u)) fun t : T => y t) ∧ Nat.card τ < Nat.card (T ⊕ σ) := by
  obtain ⟨S, p, q⟩ := v072991 k u
  obtain ⟨T, p', q'⟩ := v072991 (Algebra.adjoin k (range u)) y
  have := w361913 (u := Sum.elim (fun t : T => y t) fun i : S => u i) i fun l => w251559 (s := range u ∪ y '' T) (by
    rintro _ (⟨j, rfl⟩ | ⟨j, m, rfl⟩)
    exacts [w251559 (by rintro _ ⟨j, m, rfl⟩; exact w288192 ⟨.inr ⟨j, m⟩, rfl⟩) (q j), w288192 ⟨.inl ⟨j, m⟩, rfl⟩])
    (by rw [w123946, Algebra.adjoin_union_eq_adjoin_adjoin]; exact q' l)
  obtain ⟨j, m⟩ := not_forall.1 fun c : ∀ j, j ∈ S => h (p.comp (fun j => ⟨j, c j⟩) fun _ _ e => congrArg Subtype.val e)
  have := Finite.card_subtype_lt (p := (· ∈ S)) m
  exact ⟨T, p', by rw [Nat.card_sum] at *; exact lt_of_le_of_lt ‹_ ≤ _› (Nat.add_lt_add_left this _)⟩
end w858682.w488568

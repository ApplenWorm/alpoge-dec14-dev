import P.M87876
set_option autoImplicit false
noncomputable section
namespace w259781.w372032
open IntermediateField E291425
variable {k E : Type} [Field k] [Field E] [Algebra k E]
def w169090 (A : w877358 k E → ℤ) : Submodule k E where
  carrier := {f | ∀ v : w877358 k E, v.w961495 f (-A v)}
  add_mem' a b v := (a v).add (b v)
  zero_mem' v := v.w520643.2 (.inl rfl)
  smul_mem' c _ h v := (h v).smul c
def w282760 (A : w877358 k E → ℤ) : Cardinal := Module.rank k (w169090 A)
theorem v201174 (D : w877358 k E →₀ ℕ) {S : Finset (w877358 k E)} (h : D.support ⊆ S) : (D.degree : ℤ) = ∑ v ∈ S, (D v : ℤ) := by
  rw [← Nat.cast_sum]
  exact congrArg _ (Finset.sum_subset h fun v _ n => Finsupp.notMem_support_iff.1 n)
theorem v777704 {t : E} (ht : Transcendental k t) {ι : Type} {ω : ι → E} (h : LinearIndependent k⟮t⟯ ω) : LinearIndependent k fun p : ℕ × ι => t ^ p.1 * ω p.2 := by
  have a := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 ht))
  have b : LinearIndependent k fun i : ℕ => AdjoinSimple.gen k t ^ i := .of_comp k⟮t⟯.val.toLinearMap (by convert a using 1; ext i; simp)
  exact linearIndependent_smul b h
theorem v458770 {n : ℕ} (a : Fin n → ℕ) : Function.Injective fun s : Σ j : Fin n, Fin (a j) => ((s.2.1, s.1) : ℕ × Fin n) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ e
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  rw [show i = j from Fin.ext e1]
theorem w857491 {t ω : E} {d r e : ℕ} (l : v574918 k t ω d) (a : e + d ≤ r) (v : w877358 k E) : v.w961495 (t ^ e * ω) (-(r * max (-v.v121985 t) 0)) := by
  refine ((((v.w271392 t).mono (min_le_left _ 0)).pow e).mul (l v)).mono ?_
  generalize v.v121985 t = o
  rw [show max (-o) 0 = -min o 0 by omega, mul_neg, neg_neg, ← add_mul]
  exact mul_le_mul_of_nonpos_right (by exact_mod_cast a) (min_le_right _ _)
theorem w641148 {t : E} (ht : Transcendental k t) {n : ℕ} {ω : Fin n → E} {d a : Fin n → ℕ} (h : LinearIndependent k⟮t⟯ ω) (l : ∀ j, v574918 k t (ω j) (d j)) {r : ℕ}
    (hr : ∀ j, a j + d j ≤ r + 1) : ((∑ j, a j : ℕ) : Cardinal) ≤ w282760 fun v : w877358 k E => r * max (-v.v121985 t) 0 := by
  have i := (v777704 ht h).comp _ (v458770 a)
  have c : Cardinal.mk (Σ j : Fin n, Fin (a j)) = (∑ j, a j : ℕ) := by
    rw [Cardinal.mk_fintype, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have q : ∀ s : Σ j : Fin n, Fin (a j), s.2.1 + d s.1 ≤ r := fun s => Nat.lt_succ_iff.1 ((Nat.add_lt_add_right s.2.2 _).trans_le (hr s.1))
  exact (c.symm.trans ((Cardinal.mk_range_eq _ i.injective).symm.trans (rank_span i).symm)).trans_le
    (Submodule.rank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun s => w857491 (l s.1) (q s))))
variable [IsAlgClosed k] [CharZero k] [w030724 k E]
theorem v791119 (A A' : w877358 k E → ℤ) (w : w877358 k E) (h : ∀ v ≠ w, A' v = A v) (e : A' w = A w + 1) : w282760 A' ≤ w282760 A + 1 := by
  by_cases c : w169090 A' ≤ w169090 A
  · exact (Submodule.rank_mono c).trans le_self_add
  obtain ⟨g, g1, g2⟩ := SetLike.not_le_iff_exists.1 c
  have low : ∀ f ∈ w169090 A', w.w961495 f (-A w) → f ∈ w169090 A := fun f a b v => by
    by_cases q : v = w
    · exact q ▸ b
    · exact h v q ▸ a v
  have n : ¬ w.w961495 g (-A' w + 1) := fun b => g2 (low g g1 (b.mono (by omega)))
  have w586492 : g ≠ 0 := fun z => g2 (z ▸ zero_mem _)
  have le : w169090 A' ≤ w169090 A ⊔ Submodule.span k {g} := fun f a => by
    have u : w.w961495 (f / g) 0 := w877358.w961495.v058612 (u := g) (m := -A' w) (by rw [mul_div_cancel₀ _ w586492, add_zero]; exact a w) n
    obtain ⟨c, hc⟩ := w.w280025 u
    have b := (g1 w).mul hc
    rw [mul_sub, mul_div_cancel₀ _ w586492, mul_comm, ← Algebra.smul_def] at b
    exact Submodule.mem_sup.2 ⟨f - c • g, low _ (sub_mem a (Submodule.smul_mem _ c g1)) (b.mono (by omega)), c • g,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g), sub_add_cancel _ _⟩
  exact (Submodule.rank_mono le).trans ((Submodule.rank_add_le_rank_add_rank _ _).trans (add_le_add le_rfl ((rank_span_le _).trans_eq (Cardinal.mk_singleton g))))
theorem v896483 (B : w877358 k E →₀ ℕ) : ∀ A : w877358 k E → ℤ, w282760 (fun v => A v + B v) ≤ w282760 A + (B.degree : ℕ) := by
  classical
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add B C hB hC =>
    intro A
    rw [show (fun v => A v + (B + C) v) = fun v => (A v + B v) + C v from funext fun v => by simp [add_assoc], map_add, Nat.cast_add, ← add_assoc]
    exact (hC _).trans (add_le_add (hB A) le_rfl)
  | single w n =>
    intro A
    rw [Finsupp.degree_single]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (v791119 _ _ w (fun v q => by simp [q.symm]) (by simp [add_assoc])).trans (add_le_add ih le_rfl)
theorem v407508 {t : E} (ht : Transcendental k t) (D : w877358 k E →₀ ℕ) : ∃ h : E, h ≠ 0 ∧ ∀ v : w877358 k E, v.w961495 t 0 → v.w961495 h (D v) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, fun v _ => v.w520859⟩
  | add B C hB hC =>
    obtain ⟨a, a0, ha⟩ := hB
    obtain ⟨b, w277002, hb⟩ := hC
    exact ⟨a * b, mul_ne_zero a0 w277002, fun v q => ((ha v q).mul (hb v q)).mono (by simp)⟩
  | single w n =>
    by_cases q : w.w961495 t 0
    · obtain ⟨c, hc⟩ := w.w280025 q
      refine ⟨(t - algebraMap k E c) ^ n, pow_ne_zero _ (sub_ne_zero.2 (E291425.v941678.1 ht c)), fun v u => ?_⟩
      by_cases e : w = v
      · subst e
        exact (hc.pow n).mono (by simp)
      · exact ((u.v121055 (v.w133803 c)).pow n).mono (by simp [e])
    · exact ⟨1, one_ne_zero, fun v u => v.w520859.mono (by rw [Finsupp.single_eq_of_ne fun e : v = w => q (e ▸ u)]; rfl)⟩
theorem w713810 : w259781.w202058 := by
  intro k E _ _ _ _ _ _ t ht ω d li l D
  classical
  obtain ⟨h, h0, hh⟩ := v407508 ht D
  obtain ⟨S, s1, s2⟩ : ∃ S : Finset (w877358 k E), D.support ⊆ S ∧ ∀ v ∉ S, v.v121985 t = 0 ∧ v.v121985 h = 0 :=
    ⟨D.support ∪ ((w113498 t).union (w113498 h)).toFinset, Finset.subset_union_left, fun v n => by
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at n
      exact n.2⟩
  have fs : ∀ f : w877358 k E → ℤ, (∀ v ∉ S, f v = 0) → ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f z =>
    finsum_eq_sum_of_support_subset f fun v w573381 => by_contra fun n => w573381 (z v n)
  obtain ⟨r, r1, r2⟩ : ∃ r : ℕ, (∀ j, d j ≤ r) ∧ ∀ v ∈ S, (D v - v.v121985 h).toNat ≤ r :=
    ((Filter.eventually_all.2 fun j => Filter.eventually_ge_atTop (d j)).and
      ((Filter.eventually_all_finset S).2 fun v _ => Filter.eventually_ge_atTop _)).exists
  have le : ∀ v : w877358 k E, D v - v.v121985 h ≤ r * max (-v.v121985 t) 0 := fun v => by
    by_cases q : 0 ≤ v.v121985 t
    · have := (v.v364476 h0).1 (hh v (v.w520643.2 (.inr q)))
      exact (sub_nonpos.2 this).trans (mul_nonneg (Int.natCast_nonneg r) (le_max_right _ _))
    · have := r2 v (by_contra fun n => q (s2 v n).1.ge)
      exact (Int.toNat_le.1 this).trans (le_mul_of_one_le_right (Int.natCast_nonneg r) (by omega))
  obtain ⟨B, w747348, w583709⟩ : ∃ B : w877358 k E →₀ ℕ, B.support ⊆ S ∧ ∀ v, D v - v.v121985 h + B v = r * max (-v.v121985 t) 0 :=
    ⟨.onFinset S (fun v => (r * max (-v.v121985 t) 0 - (D v - v.v121985 h)).toNat) fun v n => by_contra fun z => n (by
        simp [s2 v z]), Finsupp.support_onFinset_subset, fun v => by
      rw [Finsupp.onFinset_apply, Int.toNat_of_nonneg (sub_nonneg.2 (le v)), add_sub_cancel]⟩
  have e : D.degree + B.degree = r * v957260 k t := by
    have a := Finset.sum_congr rfl fun v (_ : v ∈ S) => w583709 v
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← v201174 D s1, ← v201174 B w747348, ← fs _ fun v n => (s2 v n).2, w833213,
      ← fs (fun v => max (-v.v121985 t) 0) fun v n => by simp [(s2 v n).1], w710257, sub_zero] at a
    exact_mod_cast a
  have c : ∑ j, (r - d j + 1) + ∑ j, d j = r * v957260 k t + v957260 k t := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => show r - d j + 1 + d j = r + 1 by have := r1 j; omega]
    simp [mul_add, mul_comm]
  have m := v896483 B fun v => D v - v.v121985 h
  rw [funext w583709] at m
  have w : ((D.degree + v957260 k t - ∑ j, d j : ℕ) : Cardinal) ≤ w282760 fun v => D v - v.v121985 h := by
    by_cases q : ∑ j, d j ≤ D.degree + v957260 k t
    · refine (Cardinal.add_nat_le_add_nat_iff B.degree).1 (le_trans ?_ ((w641148 (a := fun j => r - d j + 1) ht li l fun j => by have := r1 j; omega).trans m))
      rw [← Nat.cast_add, Nat.cast_le]
      omega
    · rw [Nat.sub_eq_zero_of_le (not_le.1 q).le, Nat.cast_zero]
      exact zero_le
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank w
  refine ⟨fun i => h⁻¹ * (f i).1, hf.map' (LinearMap.mulLeft k h⁻¹ ∘ₗ (w169090 _).subtype) (LinearMap.ker_eq_bot.2
    ((mul_right_injective₀ (inv_ne_zero h0)).comp Subtype.val_injective)), fun i v => ?_⟩
  refine w877358.w961495.v058612 (u := h) (m := v.v121985 h) ?_ (by rw [v.v364476 h0]; omega)
  rw [mul_inv_cancel_left₀ h0]
  exact ((f i).2 v).mono (by beta_reduce; omega)
end w259781.w372032

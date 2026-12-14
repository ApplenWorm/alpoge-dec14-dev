import P.M91164
import P.M72002
import P.M91584

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix MvPolynomial w056784
open w299695 (w524132 E w981314 w042895 Le v791119 w938564 w633640 w848451 w579519)
open w810138.w250134 (w418758)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def v207062 (K : Subfield ℂ) (S : Set ℂ) : Subfield ℂ := (algebraicClosure (IntermediateField.adjoin K S) ℂ).toSubfield
section
variable {K : Subfield ℂ} {S : Set ℂ}
instance : IsAlgClosed (v207062 K S) := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
theorem w471765 {t : ℂ} : t ∈ v207062 K S ↔ IsAlgebraic (Algebra.adjoin K S) t :=
  mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff
theorem w473697 : K ≤ v207062 K S := fun t h => w471765.2
  (isAlgebraic_algebraMap (⟨t, (Algebra.adjoin K S).algebraMap_mem ⟨t, h⟩⟩ : Algebra.adjoin K S))
theorem w495455 {t : ℂ} (h : t ∈ S) : t ∈ v207062 K S :=
  w471765.2 (isAlgebraic_algebraMap (⟨t, Algebra.subset_adjoin h⟩ : Algebra.adjoin K S))
theorem w750255 {E : Subfield ℂ} (h : K ≤ E) (hS : S ⊆ E) : (IntermediateField.adjoin K S).toSubfield ≤ E :=
  Subfield.closure_le.2 (Set.union_subset (by rintro _ ⟨y, rfl⟩; exact h y.2) hS)
theorem w242535 {E : Subfield ℂ} [IsAlgClosed E] (h : K ≤ E) (hS : S ⊆ E) : v207062 K S ≤ E := fun _ ht =>
  w996827 (w532189 (w750255 h hS) (mem_algebraicClosure_iff.1 ht))
theorem v728609 {ι ι' : Type} [Fintype ι] [Fintype ι'] {a : ι → ℂ} {b : ι' → ℂ} (ha : AlgebraicIndependent K a)
    (h : ∀ i, a i ∈ v207062 K (Set.range b)) : Fintype.card ι ≤ Fintype.card ι' := by
  have w674330 : (AlgebraicIndependent.matroid K ℂ).Indep (Set.range a) := ha.to_subtype_range
  have s : Set.range a ⊆ (AlgebraicIndependent.matroid K ℂ).closure (Set.range b) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]; exact w471765.1 (h i)
  have e := (w674330.encard_le_eRk_of_subset s).trans ((Matroid.eRk_closure_eq _ _).le.trans (Matroid.eRk_le_encard _ _))
  rw [← Set.image_univ, ← Set.image_univ, ha.injective.encard_image] at e
  have := e.trans (Set.encard_image_le _ _)
  simpa [Set.encard_univ] using this
theorem w842100 [Countable K] (h : S.Countable) : Countable (v207062 K S) := by
  have : Countable (IntermediateField.adjoin K S) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.mk_le_aleph0_iff.2
      ((Set.countable_range _).union h).to_subtype) le_rfl)
  exact ((Algebraic.countable (IntermediateField.adjoin K S) ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
end

section
variable {σ τ : Type}
def w341306 (R : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℤ, w418758 P R (2 ^ R) ∧ ∀ x, f x = aeval x P
def w493005 (d : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℤ, w418758 P d 1 ∧ ∀ x, f x = aeval x P
variable {d d' R : ℕ} {f f' : (σ → ℂ) → ℂ}
theorem w493005.v122109 : w493005 0 fun _ : σ → ℂ => 1 := ⟨1, fun t ρ _ _ => by simp, fun _ => by simp⟩
theorem w493005.v910903 (i : σ) : w493005 1 fun x => x i := ⟨X i, fun t ρ _ h => by simpa using h i, fun _ => by simp⟩
theorem w493005.mono (h : w493005 d f) (l : d ≤ d') : w493005 d' f :=
  let ⟨P, a, b⟩ := h
  ⟨P, fun t ρ x y => (a t ρ x y).trans (by gcongr), b⟩
theorem w493005.mul (h : w493005 d f) (h' : w493005 d' f') : w493005 (d + d') fun x => f x * f' x := by
  obtain ⟨P, a, b⟩ := h
  obtain ⟨Q, c, e⟩ := h'
  refine ⟨P * Q, fun t ρ x y => ?_, fun x => by rw [map_mul, ← b, ← e]⟩
  rw [map_mul, norm_mul, pow_add, one_mul]
  exact mul_le_mul (by simpa using a t ρ x y) (by simpa using c t ρ x y) (norm_nonneg _) (by positivity)
theorem w493005.v227210 {ι : Type} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ} (h : ∀ i, w493005 d (f i)) :
    w493005 (s.card * d) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w493005.v122109
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact ((h a).mul ih).mono (by ring_nf; rfl)
theorem w493005.pow (h : w493005 1 f) (n : ℕ) : w493005 n fun x => f x ^ n := by simpa using w493005.v227210 (Finset.range n) fun _ => h
theorem w341306.v078602 {ι : Type} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ} (h : ∀ i, w493005 R (f i)) (c : s.card ≤ R) :
    w341306 R fun x => ∑ i ∈ s, f i x := by
  choose P a b using h
  refine ⟨∑ i ∈ s, P i, fun t ρ x y => ?_, fun x => by simp only [map_sum, b]⟩
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a i t ρ x y).trans ?_)
  rw [nsmul_eq_mul, one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c.trans Nat.lt_two_pow_self.le) (by positivity)
theorem w341306.v121055 (h : w493005 R f) (h' : w493005 R f') (c : 1 ≤ R) : w341306 R fun x => f x - f' x := by
  obtain ⟨P, a, b⟩ := h
  obtain ⟨Q, a', e⟩ := h'
  refine ⟨P - Q, fun t ρ x y => ?_, fun x => by rw [map_sub, ← b, ← e]⟩
  rw [map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (a t ρ x y) (a' t ρ x y)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two c)) (by positivity)
theorem w341306.comp {D : ℕ} {F : MvPolynomial τ ℤ} (h : w418758 F D (2 ^ D)) {e : (σ → ℂ) → τ → ℂ} (he : ∀ k, w493005 d fun x => e x k)
    (l : d * D ≤ R) (l' : D ≤ R) : w341306 R fun x => aeval (e x) F := by
  choose Q a b using he
  have k : ∀ x, aeval x (aeval Q F) = aeval (e x) F := fun x => by
    rw [← AlgHom.comp_apply, comp_aeval]; exact congrArg (aeval · F) (funext fun k => (b k x).symm)
  refine ⟨aeval Q F, fun t ρ x y => ?_, fun x => (k x).symm⟩
  rw [k]
  refine (h _ (ρ ^ d) (one_le_pow₀ x) fun i => by rw [show e t i = _ from b i t]; simpa using a i t ρ x y).trans ?_
  rw [← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two l') (pow_le_pow_right₀ x l) (by positivity) (by positivity)
theorem w341306.w876644 (h : w341306 R f) (e : σ → τ) : w341306 R fun x => f fun i => x (e i) := by
  obtain ⟨P, a, b⟩ := h
  simp only [b]
  exact w341306.comp a (fun k => w493005.v910903 (e k)) (by omega) le_rfl
theorem w303101 {K : Subfield ℂ} (h : w682469 K f) (e : σ → τ) : w682469 K fun x => f fun i => x (e i) := by
  obtain ⟨P, a, b⟩ := h
  simp only [b]
  exact w682469.ev a fun k => w682469.v910903 (e k)
theorem w182879 (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (MvPolynomial.map (Int.castRingHom ℂ) P) = aeval x P := by
  rw [eval_map, aeval_def]; rfl

def v499387 (D : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ D ∧ ∀ x, f x = eval x P
theorem w754562 {A : Type} [CommRing A] [Algebra A ℂ] (P : MvPolynomial τ A) {e : τ → MvPolynomial σ ℂ}
    (h : ∀ k, (e k).totalDegree ≤ 1) : (aeval e P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (h i)).trans (mul_one _).le)).trans (le_totalDegree hm))
theorem w988558 {A : Type} [CommRing A] [Algebra A ℂ] {P : MvPolynomial τ A} (h : P.totalDegree ≤ d) (e : τ → ℂ ⊕ σ) :
    v499387 d fun x => aeval (fun k => Sum.elim id x (e k)) P := by
  refine ⟨aeval (fun k => Sum.elim C X (e k)) P, (w754562 P fun k => by cases e k <;> simp).trans h, fun x => ?_⟩
  rw [map_aeval]
  refine (aeval_eq_eval₂Hom _ _).trans ?_
  congr 2
  · exact RingHom.ext fun a => by rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, eval_C]
  · ext k; cases e k <;> simp
theorem v499387.v121055 (h : v499387 d f) (e : σ → ℂ ⊕ τ) : v499387 d fun x => f fun k => Sum.elim id x (e k) := by
  obtain ⟨P, a, b⟩ := h
  simp only [b]
  exact w988558 a e
theorem w849119 {ι : Type} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, v499387 d (f i) ∧ ∃ y, f i y ≠ 0) :
    v499387 (s.card * d) (fun x => ∏ i ∈ s, f i x) ∧ ∃ y, ∏ i ∈ s, f i y ≠ 0 := by
  choose! P a b using fun i hi => (h i hi).1
  have e : ∀ x, ∏ i ∈ s, f i x = eval x (∏ i ∈ s, P i) := fun x => by
    rw [map_prod]; exact Finset.prod_congr rfl fun i hi => b i hi x
  refine ⟨⟨_, (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ a), e⟩, by_contra fun hn => ?_⟩
  obtain ⟨i, hi, z⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext (q := 0) fun x =>
    (e x).symm.trans (not_not.1 fun y => hn ⟨x, y⟩))
  obtain ⟨y, hy⟩ := (h i hi).2
  exact hy (by rw [b i hi, z, map_zero])
theorem v499387.hom (h : v499387 d f) (c₀ : σ) : ∃ Q : MvPolynomial σ ℂ, Q.IsHomogeneous (d + 1) ∧
    ∀ x, eval x Q = 0 ↔ (x c₀ ≠ 0 → f (fun c => x c / x c₀) = 0) := by
  obtain ⟨P, a, b⟩ := h
  refine ⟨∑ k ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (d + 1 - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun x => ?_⟩
  · have := Finset.mem_range.1 hk
    convert (isHomogeneous_X_pow c₀ (d + 1 - k)).mul (homogeneousComponent_isHomogeneous k P) using 1
    omega
  simp only [map_sum, map_mul, map_pow, eval_X]
  by_cases z : x c₀ = 0
  · refine iff_of_true (Finset.sum_eq_zero fun k hk => ?_) fun n => absurd z n
    have := Finset.mem_range.1 hk
    rw [z, zero_pow (by omega), zero_mul]
  have : ∑ k ∈ Finset.range (P.totalDegree + 1), x c₀ ^ (d + 1 - k) * eval x (homogeneousComponent k P) =
      x c₀ ^ (d + 1) * f fun c => x c / x c₀ := by
    rw [b]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    have e : x = x c₀ • fun c => x c / x c₀ := funext fun c => (mul_div_cancel₀ _ z).symm
    rw [congrArg (eval · (homogeneousComponent k P)) e]
    simp only [w145791 (homogeneousComponent_isHomogeneous k P)]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp [this, z]
theorem w529452 (σ : Type) [Fintype σ] (Z : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    s.card ≤ (2 ^ Z + 2 ^ Z + 1) ^ (Z + 1) ^ Fintype.card σ ∧ ∀ f, w720778 Z f → f ∈ s := by
  classical
  refine ⟨Finset.univ.image fun a : (σ → Fin (Z + 1)) → Fin (2 ^ Z + 2 ^ Z + 1) =>
    ∑ m, monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) ((a m : ℕ) - 2 ^ Z : ℤ),
    Finset.card_image_le.trans (by simp), fun f h => Finset.mem_image.2 ⟨fun m => ⟨(f.coeff
      (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) + 2 ^ Z).toNat, ?_⟩, Finset.mem_univ _, ?_⟩⟩
  · have := abs_le.1 (h.2 (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)))
    zify
    rw [Int.toNat_of_nonneg (by linarith)]
    linarith
  have inj : Function.Injective fun m : σ → Fin (Z + 1) => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ) :=
    fun m m' e => funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)
  have nn : ∀ m, ((f.coeff m + 2 ^ Z).toNat : ℤ) - 2 ^ Z = f.coeff m := fun m => by
    rw [Int.toNat_of_nonneg (by linarith [abs_le.1 (h.2 m)])]; ring
  simp only [nn]
  rw [← Finset.sum_image (f := fun m => monomial m (f.coeff m)) fun _ _ _ _ e => inj e]
  refine (Finset.sum_subset (fun d hd => Finset.mem_image.2 ⟨fun i => ⟨d i, Nat.lt_succ_of_le
    (((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree f i)).trans h.1)⟩, Finset.mem_univ _,
    Finsupp.ext fun _ => rfl⟩) fun d _ hd => by rw [notMem_support_iff.1 hd, map_zero]).symm.trans f.as_sum.symm
end

theorem w024099 (w113447 : w697402) (w586492 : F.w579015) {α₀ α β : Type} [Fintype α₀] [Fintype α] [Fintype β] {R : ℕ} (w595790 : w299695.w524132 R)
    (c1 : Fintype.card (α₀ ⊕ α) ≤ R) (c2 : Fintype.card β ≤ R) (K : Subfield ℂ) [Countable K] (a₀ : α₀ → ℂ) (a : α → ℂ)
    (b : β → ℂ) : (∃ f : MvPolynomial (α₀ ⊕ α) ℤ, w418758 f (E 2 R) (2 ^ E 2 R) ∧ aeval (Sum.elim a₀ a) f = 0 ∧
      ∃ y, aeval (Sum.elim a₀ y) f ≠ 0) ∨ ∃ a' b', AlgebraicIndependent K a' ∧
      (∀ f, w341306 R f → f (Sum.elim (Sum.elim a₀ a) b) = 0 → f (Sum.elim (Sum.elim a₀ a') b') = 0) ∧
      ∀ f, w682469 K f → f (Sum.elim (Sum.elim a₀ a') b') = 0 → f (Sum.elim (Sum.elim a₀ a) b) = 0 := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  let φ : MvPolynomial (α₀ ⊕ α) ℂ →ₐ[ℂ] MvPolynomial α ℂ := aeval (Sum.elim (fun i => C (a₀ i)) X)
  have e : ∀ y P, eval y (φ P) = eval (Sum.elim a₀ y) P := fun y P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; cases i <;> simp [φ]
  have m : ∀ P, P ∈ RingHom.ker φ ↔ ∀ y, eval (Sum.elim a₀ y) P = 0 := fun P =>
    ⟨fun h y => by rw [← e, RingHom.mem_ker.1 h, map_zero], fun h => MvPolynomial.funext fun y => by rw [e, h, map_zero]⟩
  obtain ⟨q, ⟨w087246, w105579, w358612⟩, w862949⟩ := w113447 _ β R w595790 c1 c2 (Sum.elim a₀ a) b (RingHom.ker φ) ⟨RingHom.ker_isPrime φ,
    fun P h => (m P).1 h a, fun f x y => (m _).2 fun z => by
      rw [w182879]; exact by_contra fun w => hn ⟨f, x, y, z, w⟩⟩
  obtain ⟨x, x1, w838305⟩ := w586492 _ q K w087246 (Set.countable_coe_iff.1 inferInstance)
  have w862646 : ∀ P ∈ q, eval x P = 0 := x1
  have ex : Sum.elim (Sum.elim a₀ fun i => x (.inl (.inr i))) (fun i => x (.inr i)) = x := by
    ext ((i | i) | i)
    · have := w862646 _ ((w862949 (X (.inl i) - C (a₀ i))).2 ((m _).2 fun y => by simp))
      simp only [map_sub, rename_X, rename_C, eval_X, eval_C] at this
      exact (sub_eq_zero.1 this).symm
    all_goals rfl
  refine ⟨fun i => x (.inl (.inr i)), fun i => x (.inr i), algebraicIndependent_iff.2 fun P h => ?_, ?_, ?_⟩
  · have o : Over K (rename (Sum.inl : _ → (α₀ ⊕ α) ⊕ β) (rename Sum.inr (MvPolynomial.map K.subtype P))) :=
      v109832.2 ⟨rename Sum.inl (rename Sum.inr P), by rw [map_rename, map_rename]⟩
    have := (m _).1 ((w862949 _).1 (w838305 _ o (by rw [eval_rename, eval_rename, eval_map]; exact h)))
    refine map_injective K.subtype K.subtype.injective (MvPolynomial.funext fun y => ?_)
    have := this y
    rw [eval_rename] at this
    rw [map_zero, map_zero]
    exact this
  · rintro f ⟨P, p1, p2⟩ h
    rw [ex, p2, ← w182879]
    exact w862646 _ (w358612 P p1 (p2 _ ▸ h))
  · rintro f ⟨P, p1, p2⟩ h
    rw [ex, p2] at h
    rw [p2]
    exact w105579 _ (w838305 P p1 h)
end w228282.w018871

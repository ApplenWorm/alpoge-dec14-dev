import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w399838.K.w559729
open Matrix MvPolynomial

variable {K a ι σ μ ν : Type} [Field K] {V : ValuationSubring K} [Fintype ι] [Fintype σ] [Fintype ν]
theorem w953931 {A : Matrix a ι K} {u : ι → K} (h : ∀ i j, A i j ∈ V) (l : ∀ j, V.valuation (u j) < 1) (i : a) :
    V.valuation ((A *ᵥ u) i) < 1 := V.valuation.map_sum_lt one_ne_zero fun j _ => by
  rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (h i j)) zero_le (l j)
theorem w775305 (T : Matrix a ι K) (h : ∀ v, (∀ j, v j ∈ V) → (∀ i, V.valuation ((T *ᵥ v) i) < 1) →
    ∃ w, T *ᵥ w = T *ᵥ v ∧ ∀ j, V.valuation (w j) < 1) (x : ι → K) (hx : ∀ i, (T *ᵥ x) i ∈ V) : ∃ y, T *ᵥ y = T *ᵥ x ∧ ∀ j, y j ∈ V := by
  classical
  suffices ∀ (J : Finset ι) (π : Matrix ι ι K), T * π = T → (∀ i j, π i j ∈ V) → (∀ i ∉ J, π i = 0) → ∃ y, T *ᵥ y = T *ᵥ x ∧ ∀ j, y j ∈ V from
    this Finset.univ 1 (Matrix.mul_one T) (fun i j => by rw [one_apply]; split_ifs; exacts [one_mem V, zero_mem V]) (by simp)
  intro J
  induction J using Finset.strongInduction with | _ J ih =>
  intro π e p z
  have t : ∀ u, T *ᵥ π *ᵥ u = T *ᵥ u := fun u => by rw [mulVec_mulVec, e]
  have s : ∀ u, ∀ i ∉ J, (π *ᵥ u) i = 0 := fun u i m => show π i ⬝ᵥ u = 0 by rw [z i m, zero_dotProduct]
  by_contra n
  obtain ⟨j₁, n1⟩ := not_forall.1 fun q => n ⟨_, t x, q⟩
  obtain ⟨j, -, m⟩ := Finset.exists_max_image Finset.univ (fun j => V.valuation ((π *ᵥ x) j)) ⟨j₁, Finset.mem_univ _⟩
  have c1 := (not_le.1 (mt (V.valuation_le_one_iff _).1 n1)).trans_le (m j₁ (Finset.mem_univ _))
  have c0 : (π *ᵥ x) j ≠ 0 := fun q => by simp [q] at c1
  have v1 : ∀ i, (((π *ᵥ x) j)⁻¹ • π *ᵥ x) i ∈ V := fun i => (V.valuation_le_one_iff _).1 (by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (m i (Finset.mem_univ _)) zero_le)
  obtain ⟨w, w247127, w187560⟩ := h _ v1 fun i => by
    rw [mulVec_smul, t, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    exact (inv_mul_lt_one₀ (one_pos.trans c1)).2 (((V.valuation_le_one_iff _).2 (hx i)).trans_lt c1)
  obtain ⟨k, hk⟩ : ∃ k, k = ((π *ᵥ x) j)⁻¹ • π *ᵥ x - π *ᵥ w := ⟨_, rfl⟩
  have w456038 : T *ᵥ k = 0 := by rw [hk, mulVec_sub, t w, w247127, sub_self]
  have w475049 : ∀ i, k i ∈ V := fun i => hk ▸ sub_mem (v1 i) ((V.valuation_le_one_iff _).1 (w953931 p w187560 i).le)
  have w303567 : V.valuation (k j) = 1 := by
    rw [hk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ c0]; exact V.valuation.map_one_sub_of_lt (w953931 p w187560 j)
  have w824431 : ∀ i ∉ J, k i = 0 := fun i q => by simp [hk, s _ i q]
  refine n (ih _ (Finset.erase_ssubset (by_contra fun q => c0 (s x j q))) (π - vecMulVec k ((k j)⁻¹ • π j))
    (by rw [Matrix.mul_sub, e, mul_vecMulVec, w456038, zero_vecMulVec, sub_zero]) (fun i l => sub_mem (p i l) (mul_mem (w475049 i) (mul_mem
      ((V.valuation_le_one_iff _).1 (by rw [map_inv₀, w303567, inv_one])) (p j l)))) fun i q => funext fun l => ?_)
  change π i l - k i * ((k j)⁻¹ * π j l) = 0
  rcases eq_or_ne i j with rfl | r
  · rw [mul_inv_cancel_left₀ (fun q => by simp [q] at w303567), sub_self]
  · replace q : i ∉ J := fun u => q (Finset.mem_erase.2 ⟨r, u⟩)
    simp [z i q, w824431 i q]
open scoped ComplexOrder in
theorem v376252 (T : Matrix a ι ℂ) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : κ → a), Fintype.card κ ≤ Fintype.card ι ∧
    T * ((T.submatrix f id)ᴴ * ((T.submatrix f id * (T.submatrix f id)ᴴ)⁻¹ * T.submatrix f id)) = T := by
  classical
  obtain ⟨κ, f, -, s, l⟩ := exists_linearIndependent' ℂ T.row
  have := l.finite
  letI := Fintype.ofFinite κ
  refine ⟨κ, this, inferInstance, f, l.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card ℂ), ?_⟩
  choose c h using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (s.ge (Submodule.subset_span ⟨j, rfl⟩))
  have k : of c * T.submatrix f id = T := by ext x y; simpa [mul_apply] using congrFun (h x) y
  have u := (PosDef.mul_conjTranspose_self (T.submatrix f id) (vecMul_injective_iff.2 l)).isUnit
  generalize T.submatrix f id = M at *
  rw [← k, Matrix.mul_assoc, ← Matrix.mul_assoc M, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 u)]

def w201609 (P : K → Prop) (x : μ → MvPolynomial σ K) : Prop := ∀ i m, P ((x i).coeff m)
variable (M : Matrix μ ν (MvPolynomial σ K)) (s : Finset (σ →₀ ℕ))
def w165243 (v : ν × s → K) (j : ν) : MvPolynomial σ K := ∑ m : s, monomial m.1 (v (j, m))
def v401834 : Matrix (μ × (σ →₀ ℕ)) (ν × s) K := of fun i j => (M i.1 j.1 * monomial j.2.1 1).coeff i.2
variable {M s}
theorem w327925 (v : ν × s → K) (i) : (v401834 M s *ᵥ v) i = ((M *ᵥ w165243 s v) i.1).coeff i.2 := by
  simp only [v401834, w165243, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm, ← coeff_C_mul, mul_left_comm, C_mul_monomial, mul_one]
theorem w339769 {v w : ν × s → K} : v401834 M s *ᵥ v = v401834 M s *ᵥ w ↔ M *ᵥ w165243 s v = M *ᵥ w165243 s w :=
  ⟨fun e => funext fun i => MvPolynomial.ext _ _ fun m => by rw [← w327925 v (i, m), e, w327925], fun e => funext fun i => by rw [w327925, e, w327925]⟩
theorem w354923 (v : ν × s → K) (j) (m : s) : (w165243 s v j).coeff m = v (j, m) := by
  classical
  simp [w165243, coeff_sum, coeff_monomial, Subtype.coe_inj]
theorem w299844 (v : ν × s → K) (j) {m} (h : m ∉ s) : (w165243 s v j).coeff m = 0 := by
  classical
  rw [w165243, coeff_sum]
  exact Finset.sum_eq_zero fun n _ => by rw [coeff_monomial, if_neg fun e : n.1 = m => h (e ▸ n.2)]
theorem w805805 {P : K → Prop} (z : P 0) {v : ν × s → K} : w201609 P (w165243 s v) ↔ ∀ j, P (v j) :=
  ⟨fun h j => w354923 v j.1 j.2 ▸ h _ _, fun h j m => (em (m ∈ s)).elim (fun q => (w354923 v j ⟨m, q⟩).symm ▸ h _) fun q => (w299844 v j q).symm ▸ z⟩
theorem w322772 {x : ν → MvPolynomial σ K} (h : ∀ j, ∀ m ∉ s, (x j).coeff m = 0) : ∃ v, w165243 s v = x :=
  ⟨fun j => (x j.1).coeff j.2, funext fun j => MvPolynomial.ext _ _ fun m => (em (m ∈ s)).elim (fun q => w354923 _ j ⟨m, q⟩)
    fun q => (w299844 _ j q).trans (h j m q).symm⟩
theorem box (σ : Type) [Fintype σ] (D : ℕ) : ∃ s : Finset (σ →₀ ℕ), s.card ≤ (D + 1) ^ Fintype.card σ ∧
    ∀ P : MvPolynomial σ K, P.totalDegree ≤ D → ∀ m ∉ s, P.coeff m = 0 := by
  classical
  refine ⟨Finset.univ.image fun t : σ → Fin (D + 1) => Finsupp.equivFunOnFinite.symm fun i => t i, Finset.card_image_le.trans_eq (by simp),
    fun P l m q => by_contra fun n => q (Finset.mem_image.2 ⟨fun i => ⟨m i, Nat.lt_succ_of_le ((monomial_le_degreeOf i
      (mem_support_iff.2 n)).trans ((degreeOf_le_totalDegree P i).trans l))⟩, Finset.mem_univ _, by ext; simp⟩)⟩
theorem w384715 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (P : MvPolynomial σ B) (h : ∀ m, ∃ c, f c = P.coeff m) :
    ∃ Q, map f Q = P ∧ Q.totalDegree ≤ P.totalDegree := by
  choose c h using h
  exact ⟨∑ m ∈ P.support, monomial m (c m), by simp [map_monomial, h],
    totalDegree_finsetSum_le fun m q => (totalDegree_monomial_le _ _).trans (le_totalDegree q)⟩
theorem v797047 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (P : MvPolynomial σ A) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)
theorem v163401 {x : μ → MvPolynomial σ V} : map (IsLocalRing.residue V) ∘ x = 0 ↔ w201609 (V.valuation · < 1) (map V.subtype ∘ x) :=
  funext_iff.trans (forall_congr' fun i => MvPolynomial.ext_iff.trans (forall_congr' fun m => by
    simp [coeff_map, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff, -IsLocalRing.mem_maximalIdeal]))
variable (V M) in
def w897359 (Q : (ν → MvPolynomial σ K) → Prop) : Prop :=
  ∀ v, Q v → w201609 (V.valuation · < 1) (M *ᵥ v) → ∃ w, M *ᵥ w = M *ᵥ v ∧ w201609 (V.valuation · < 1) w
theorem lift {R D : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ R ∧ ∀ m, (M i j).coeff m ∈ V)
    (he : ∀ N : Matrix μ ν (MvPolynomial σ (IsLocalRing.ResidueField V)), (∀ i j, (N i j).totalDegree ≤ R) → ∀ x, N *ᵥ x = 0 →
      x ∈ Submodule.span (MvPolynomial σ (IsLocalRing.ResidueField V)) {y | N *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ D})
    (w942729 : w897359 V M fun v => ∀ j, (v j).totalDegree ≤ D) : w897359 V M (w201609 (· ∈ V)) := fun v v1 v2 => by
  have up := fun (P : MvPolynomial σ K) (h : ∀ m, P.coeff m ∈ V) => w384715 V.subtype P fun m => ⟨⟨_, h m⟩, rfl⟩
  have w807418 := fun P : MvPolynomial σ _ => w384715 (IsLocalRing.residue V) P fun _ => IsLocalRing.residue_surjective _
  choose N n1 w570428 using fun i j => up _ (hM i j).2
  obtain rfl : (of N).map (map V.subtype) = M := Matrix.ext n1
  replace he := he ((of N).map (map (IsLocalRing.residue V))) fun i j => (v797047 _ _).trans ((w570428 i j).trans (hM i j).1)
  generalize of N = N at v2 he w942729 ⊢
  have mv : ∀ {B : Type} [CommRing B] (f : V →+* B) u, N.map (map f) *ᵥ (map f ∘ u) = map f ∘ (N *ᵥ u) := fun f u =>
    funext fun i => ((map f).map_mulVec N u i).symm
  have w582664 : ∀ {B : Type} [CommRing B] (f : V →+* B) (u u' : ν → MvPolynomial σ V), map f ∘ (u - u') = map f ∘ u - map f ∘ u' := fun f u u' =>
    funext fun _ => map_sub _ _ _
  choose u u1 _ using fun j => up _ (v1 j)
  obtain rfl : map V.subtype ∘ u = v := funext u1
  obtain ⟨k, w456038, w475049⟩ : ∃ k, N *ᵥ k = 0 ∧ map (IsLocalRing.residue V) ∘ k = map (IsLocalRing.residue V) ∘ u := by
    have := he _ ((mv _ u).trans (v163401.2 (mv V.subtype u ▸ v2)))
    generalize map (IsLocalRing.residue V) ∘ u = g at this
    induction this using Submodule.span_induction with
    | mem g h =>
      choose t t1 t2 using fun j => w807418 (g j)
      obtain rfl : map (IsLocalRing.residue V) ∘ t = g := funext t1
      obtain ⟨w, w247127, w187560⟩ := w942729 (map V.subtype ∘ t) (fun j => (v797047 _ _).trans ((t2 j).trans (h.2 j))) 
        (by rw [mv]; exact v163401.1 ((mv _ t).symm.trans h.1))
      choose r r1 _ using fun j => up (w j) fun m => (V.valuation_le_one_iff _).1 (w187560 j m).le
      obtain rfl : map V.subtype ∘ r = w := funext r1
      rw [mv, mv] at w247127
      exact ⟨t - r, by rw [mulVec_sub, (map_injective _ V.subtype_injective).comp_left w247127, sub_self], by rw [w582664, v163401.2 w187560, sub_zero]⟩
    | zero => exact ⟨0, mulVec_zero _, funext fun _ => map_zero _⟩
    | add _ _ _ _ p q =>
      obtain ⟨k, p, rfl⟩ := p
      obtain ⟨l, q, rfl⟩ := q
      exact ⟨k + l, by rw [mulVec_add, p, q, add_zero], funext fun _ => map_add _ _ _⟩
    | smul c _ _ p =>
      obtain ⟨k, p, rfl⟩ := p
      obtain ⟨c, rfl, -⟩ := w807418 c
      exact ⟨c • k, by rw [mulVec_smul, p, smul_zero], funext fun _ => map_mul _ _ _⟩
  exact ⟨map V.subtype ∘ (u - k), by rw [mv, mv, mulVec_sub, w456038, sub_zero], v163401.1 (by rw [w582664, w475049, sub_self])⟩
theorem v926915 {P : MvPolynomial σ K} {R : ℕ} (h : P.IsHomogeneous R) (d : ℕ) (Q : MvPolynomial σ K) :
    homogeneousComponent (R + d) (P * Q) = P * homogeneousComponent d Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    have := isHomogeneous_monomial c (rfl : m.degree = _)
    rw [homogeneousComponent_of_mem (h.mul this), homogeneousComponent_of_mem this]
    simp
  | add p q a b => rw [mul_add, map_add, map_add, a, b, mul_add]
theorem w947021 {R d : ℕ} (hM : ∀ i j, (M i j).IsHomogeneous R) (l : w897359 V M (w201609 (· ∈ V))) {x : ν → MvPolynomial σ K}
    (hx : ∀ j, (x j).IsHomogeneous d) (i : w201609 (· ∈ V) (M *ᵥ x)) : ∃ y, M *ᵥ y = M *ᵥ x ∧ w201609 (· ∈ V) y := by
  obtain ⟨s, hs⟩ : ∃ s : Finset (σ →₀ ℕ), ∀ m, m ∈ s ↔ m.degree = d :=
    ⟨_, fun _ => ((Finsupp.finite_of_degree_le d).subset (t := {m | m.degree = d}) fun _ => le_of_eq).mem_toFinset⟩
  have ex := fun {x : ν → MvPolynomial σ K} (h : ∀ j, (x j).IsHomogeneous d) => w322772 (s := s) fun j m q => (h j).coeff_eq_zero (mt (hs m).2 q)
  have c : ∀ u, M *ᵥ (homogeneousComponent d ∘ u) = homogeneousComponent (R + d) ∘ (M *ᵥ u) := fun u => funext fun i => by
    simp [mulVec, dotProduct, v926915 (hM _ _)]
  obtain ⟨x, rfl⟩ := ex hx
  obtain ⟨y, w223984, y2⟩ := w775305 (V := V) (v401834 M s) (fun v v1 v2 => by
    obtain ⟨w, w247127, w187560⟩ := l _ ((w805805 (zero_mem V)).2 v1) fun i m => w327925 v (i, m) ▸ v2 _
    obtain ⟨u, e⟩ := ex (x := homogeneousComponent d ∘ w) fun j => homogeneousComponent_isHomogeneous _ _
    refine ⟨u, w339769.2 ?_, (w805805 (P := (V.valuation · < 1)) (by simp)).1 (e ▸ fun j m => ?_)⟩
    · rw [e, c, w247127, ← c]
      refine congrArg _ (funext fun j => MvPolynomial.ext _ _ fun m => (coeff_homogeneousComponent _ _ _).trans ?_)
      split_ifs with q
      exacts [rfl, (w299844 v j (mt (hs m).1 q)).symm]
    · rw [Function.comp, coeff_homogeneousComponent]
      split_ifs
      exacts [w187560 j m, by simp]) x fun j => w327925 x j ▸ i _ _
  exact ⟨_, w339769.1 w223984, (w805805 (zero_mem V)).2 y2⟩
def w308761 : MvPolynomial (Option σ) K →ₐ[K] MvPolynomial σ K := aeval fun o => o.elim 1 X
theorem w363312 (m : Option σ →₀ ℕ) (c : K) : w308761 (monomial m c) = monomial m.some c := by
  simp [w308761, aeval_monomial, monomial_eq, Finsupp.prod_fintype, Fintype.prod_option]
theorem v201174 (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree := by simp [Finsupp.degree_eq_sum, Fintype.sum_option]
theorem hom {d : ℕ} {P : MvPolynomial σ K} (h : P.totalDegree ≤ d) : ∃ Q, Q.IsHomogeneous d ∧ w308761 Q = P :=
  ⟨∑ m ∈ P.support, monomial (m.optionElim (d - m.degree)) (P.coeff m), .sum _ _ _ fun m q => isHomogeneous_monomial _ (by
    rw [v201174, Finsupp.some_optionElim, Finsupp.optionElim_apply_none]; exact Nat.sub_add_cancel ((le_totalDegree q).trans h)),
    by simp [w363312]⟩
open Classical in
theorem w614932 (Q : MvPolynomial (Option σ) K) (n) : (w308761 Q).coeff n = ∑ m ∈ Q.support, if m.some = n then Q.coeff m else 0 := by
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, w363312, coeff_sum, coeff_monomial]
theorem co {P : K → Prop} (z : P 0) {d : ℕ} {Q : MvPolynomial (Option σ) K} (h : Q.IsHomogeneous d) (p : ∀ n, P ((w308761 Q).coeff n)) (m) :
    P (Q.coeff m) := (eq_or_ne (Q.coeff m) 0).elim (fun e => e ▸ z) fun n => by
  have := p m.some
  rwa [w614932, Finset.sum_eq_single m (fun k q r => ?_) fun q => (q (mem_support_iff.2 n)).elim, if_pos rfl] at this
  refine if_neg fun e => r ?_
  have a := by_contra fun t : ¬ m.degree = d => n (h.coeff_eq_zero t)
  have b := by_contra fun t : ¬ k.degree = d => mem_support_iff.1 q (h.coeff_eq_zero t)
  rw [v201174] at a b
  ext (_ | i)
  exacts [by rw [e] at b; omega, DFunLike.congr_fun e i]
theorem w937391 {R : ℕ} {P : K → Prop} (z : P 0) (hM : ∀ i j, (M i j).totalDegree ≤ R ∧ ∀ m, P ((M i j).coeff m))
    (l : ∀ N : Matrix μ ν (MvPolynomial (Option σ) K), (∀ i j, (N i j).totalDegree ≤ R ∧ ∀ m, P ((N i j).coeff m)) → w897359 V N (w201609 (· ∈ V)))
    (x : ν → MvPolynomial σ K) (i : w201609 (· ∈ V) (M *ᵥ x)) : ∃ y, M *ᵥ y = M *ᵥ x ∧ w201609 (· ∈ V) y := by
  choose N n1 w570428 using fun i j => hom (hM i j).1
  choose u u1 w780697 using fun j => hom (Finset.le_sup (f := fun j => (x j).totalDegree) (Finset.mem_univ j))
  obtain rfl : (of N).map w308761 = M := Matrix.ext w570428
  obtain rfl : w308761 ∘ u = x := funext w780697
  have mv : ∀ u, (of N).map w308761 *ᵥ (w308761 ∘ u) = w308761 ∘ (of N *ᵥ u) := fun u => funext fun i => (w308761.toRingHom.map_mulVec (of N) u i).symm
  rw [mv] at i
  obtain ⟨y, w223984, y2⟩ := w947021 (M := of N) n1 (l _ fun i j => ⟨(n1 i j).totalDegree_le, co z (n1 i j) (hM i j).2⟩) u1 fun k =>
    co (P := (· ∈ V)) (zero_mem V) (.sum _ _ _ fun j _ => (n1 k j).mul (u1 j)) (i k)
  refine ⟨w308761 ∘ y, by rw [mv, mv, w223984], fun j n => ?_⟩
  rw [Function.comp, w614932]
  exact sum_mem fun m _ => by split_ifs; exacts [y2 j m, zero_mem V]

end w399838.K.w559729

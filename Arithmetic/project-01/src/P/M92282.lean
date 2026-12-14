import P.M62711
set_option autoImplicit false

noncomputable section
namespace w249175.P.w044580
open MvPolynomial Matrix
open Fintype (card)

theorem w716387 (v : w294945) (C : ℕ) : 0 ≤ wt v C := by
  unfold wt
  split_ifs
  exacts [zero_le_one, Nat.cast_nonneg C]

theorem w322135 (v : w294945) {a b : ℕ} (h : a ≤ b) : wt v a ≤ wt v b := by
  unfold wt
  split_ifs
  exacts [le_rfl, Nat.cast_le.2 h]

theorem w386313 (v : w294945) (a b n : ℕ) : wt v (a * b ^ n) = wt v a * wt v b ^ n := by
  unfold wt
  split_ifs
  · rw [one_pow, mul_one]
  · rw [Nat.cast_mul, Nat.cast_pow]

theorem w294602 (v : w294945) {a : ℕ} (h : 0 < a) : 1 ≤ wt v a := by
  unfold wt
  split_ifs
  exacts [le_rfl, Nat.one_le_cast.2 h]

theorem v812981 (v : w294945) {α : Type} [Fintype α] (f : α → Q) (B : ℝ) (w858269 : 0 ≤ B) (h : ∀ i, v (f i) ≤ B) :
    v (∑ i, f i) ≤ wt v (card α) * B := by
  unfold wt
  split_ifs with w173738
  · rw [one_mul]
    exact Finset.sum_induction f (fun a => v a ≤ B) (fun a b p q => (w173738 a b).trans (max_le p q))
      ((map_zero v).trans_le w858269) fun i _ => h i
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => h i).trans_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ]

theorem v743440 (v : w294945) {W : Type} [Fintype W] [DecidableEq W] (M : Matrix W W Q) (B : W → ℝ) (h : ∀ i j, v (M i j) ≤ B j) :
    v M.det ≤ wt v (card W).factorial * ∏ j, B j := by
  rw [det_apply', ← Fintype.card_perm]
  refine v812981 v _ _ (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ => ?_
  have s : v ((Equiv.Perm.sign σ : ℤ) : Q) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [map_mul, s, one_mul, map_prod]
  exact Finset.prod_le_prod₀ (fun j _ => v.nonneg _) fun j _ => h _ j

theorem w393342 (v : w294945) {ι : Type} [Finite ι] (x : ι → Q) (i : ι) : v (x i) ≤ v558972 v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

theorem w986438 (v : w294945) {ι : Type} (x : ι → Q) : 0 ≤ v558972 v x := Real.iSup_nonneg fun _ => v.nonneg _

theorem v952775 (x t n N : ℕ) (hx : 4 ≤ x) (h : t ≤ x) (hn : n ≤ x) (hN : N ≤ (t + 1) ^ n) :
    N ≤ (x ^ x ^ x ^ x ^ x).factorial ∧ N.factorial * (x ^ x) ^ N ≤ (x ^ x ^ x ^ x ^ x).factorial := by
  have x0 : 0 < x := by omega
  have a0 : t + 1 ≤ x ^ 2 := by nlinarith
  have h1 : N ≤ x ^ (2 * x) := by
    rw [pow_mul]
    exact hN.trans ((Nat.pow_le_pow_left a0 n).trans (Nat.pow_le_pow_right (pow_pos x0 2) hn))
  have h2 : N.factorial * (x ^ x) ^ N ≤ x ^ ((2 * x + x) * x ^ (2 * x)) := by
    rw [pow_mul x (2 * x + x)]
    refine le_trans ?_ (Nat.pow_le_pow_right (pow_pos x0 _) h1)
    rw [pow_add, mul_pow]
    exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left h1 N))
  have a1 : 2 * x + x ≤ x ^ 2 := by nlinarith
  have h3 : (2 * x + x) * x ^ (2 * x) ≤ x ^ (2 + 2 * x) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ a1
  have a2 : 2 ≤ x ^ x := le_trans (by omega) (Nat.le_self_pow x0.ne' x)
  have a3 : 2 + 2 * x ≤ 2 * x + x := by omega
  have h4 : 2 + 2 * x ≤ x ^ x ^ x := (a3.trans a1).trans (Nat.pow_le_pow_right x0 a2)
  have h5 := (h2.trans (Nat.pow_le_pow_right x0 (h3.trans (Nat.pow_le_pow_right x0 h4)))).trans (Nat.self_le_factorial _)
  exact ⟨((Nat.self_le_factorial N).trans (Nat.le_mul_of_pos_right _ (pow_pos (pow_pos x0 x) N))).trans h5, h5⟩

variable {ι : Type} {e : ℕ}
def w130284 (w : Fin e → ι) : ι →₀ ℕ := ∑ s, Finsupp.single (w s) 1

theorem w133745 (w : Fin e → ι) : (w130284 w).degree = e := by
  rw [w130284, map_sum]
  simp

theorem v319936 [Finite ι] (v : w294945) (y : ι → Q) (γ : ι →₀ ℕ) : v (eval y (monomial γ 1)) ≤ v558972 v y ^ γ.degree := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have e1 : (monomial (f + g) 1 : MvPolynomial ι Q) = monomial f 1 * monomial g 1 := by rw [monomial_mul, mul_one]
    rw [e1, map_mul, map_mul, map_add, pow_add]
    exact mul_le_mul hf hg (v.nonneg _) (pow_nonneg (w986438 v y) _)
  | single a b =>
    rw [← X_pow_eq_monomial, map_pow, eval_X, map_pow, Finsupp.degree_single]
    exact pow_le_pow_left₀ (v.nonneg _) (w393342 v y a) b

variable [Fintype ι]
def v662648 (a : (Fin e → ι) → Q) : MvPolynomial ι Q := ∑ w, monomial (w130284 w) (a w)

theorem w182276 (a : (Fin e → ι) → Q) : (v662648 a).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun w _ => isHomogeneous_monomial _ (w133745 w)

theorem w556762 (y : ι → Q) (a : (Fin e → ι) → Q) : eval y (v662648 a) = a ⬝ᵥ v454453 e y := by
  rw [v662648, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : (∏ s, X (w s) : MvPolynomial ι Q) = monomial (w130284 w) 1 := (monomial_sum_one _ _).symm
  have h : monomial (w130284 w) (a w) = C (a w) * ∏ s, X (w s) := by rw [h1, C_mul_monomial, mul_one]
  rw [h, map_mul, eval_C, map_prod]
  simp only [eval_X, v454453]

open Classical in
theorem w422021 (a : (Fin e → ι) → Q) (γ α : ι →₀ ℕ) :
    (monomial γ 1 * v662648 a).coeff α = ∑ w, if γ + w130284 w = α then a w else 0 := by
  simp only [v662648, Finset.mul_sum, monomial_mul, one_mul, coeff_sum, coeff_monomial]

theorem w616247 (k : w036667) (a : (Fin e → ι) → Q) (h : ∀ w, a w ∈ k) (γ α : ι →₀ ℕ) : (monomial γ 1 * v662648 a).coeff α ∈ k := by
  rw [w422021]
  refine sum_mem fun w _ => ?_
  split_ifs
  exacts [h w, zero_mem k]

theorem w412452 (v : w294945) (a : (Fin e → ι) → Q) (B : ℝ) (w858269 : 0 ≤ B) (h : ∀ w, v (a w) ≤ B) (γ α : ι →₀ ℕ) :
    v ((monomial γ 1 * v662648 a).coeff α) ≤ wt v (card ι ^ e) * B := by
  have c : card (Fin e → ι) = card ι ^ e := by rw [Fintype.card_fun, Fintype.card_fin]
  rw [w422021, ← c]
  refine v812981 v _ B w858269 fun w => ?_
  split_ifs
  exacts [h w, (map_zero v).trans_le w858269]

theorem v537254 {J : Type} (t : ℕ) (s : J → MvPolynomial ι Q) (h : ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span (Set.range s)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (c γ : W → ι →₀ ℕ) (j : W → J) (M : Matrix W W Q), card W ≤ (t + 1) ^ card ι ∧
      (∀ w, (c w).degree = t) ∧ (∀ α : ι →₀ ℕ, α.degree = t → ∃ w, c w = α) ∧
      (∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P = ∑ w, monomial (c w) (P.coeff (c w))) ∧
      (∀ a b, M a b = (monomial (γ a) 1 * s (j a)).coeff (c b)) ∧ M.det ≠ 0 := by
  classical
  let W := {α : ι →₀ ℕ // α.degree = t}
  let φ : W → ι → Fin (t + 1) := fun α i => ⟨α.1 i, Nat.lt_succ_of_le ((Finsupp.le_degree i α.1).trans_eq α.2)⟩
  have inj : Function.Injective φ := fun a b e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))
  have : Finite W := Finite.of_injective φ inj
  let _ := Fintype.ofFinite W
  let ρ : MvPolynomial ι Q →ₗ[Q] W → Q := LinearMap.pi fun α => lcoeff Q α.1
  let r : (ι →₀ ℕ) × J → W → Q := fun p => ρ (monomial p.1 1 * s p.2)
  have h1 : ∀ P ∈ Ideal.span (Set.range s), ∀ A, ρ (A * P) ∈ Submodule.span Q (Set.range r) := fun P hP => by
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨j, rfl⟩ := hP
      intro A
      induction A using MvPolynomial.induction_on' with
      | monomial u a =>
        have e1 : monomial u a * s j = a • (monomial u 1 * s j) := by rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
        rw [e1, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u, j), rfl⟩)
      | add p q hp hq =>
        rw [add_mul, map_add]
        exact add_mem hp hq
    | zero =>
      intro A
      rw [mul_zero, map_zero]
      exact zero_mem _
    | add p q _ _ hp hq =>
      intro A
      rw [mul_add, map_add]
      exact add_mem (hp A) (hq A)
    | smul a p _ hp =>
      intro A
      rw [smul_eq_mul, ← mul_assoc]
      exact hp _
  have top : ⊤ ≤ Submodule.span Q (Set.range r) := by
    rw [← (Pi.basisFun Q W).span_eq, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    have e1 : Pi.basisFun Q W α = ρ (1 * monomial α.1 1) := funext fun β => by
      rw [Pi.basisFun_apply, one_mul, Pi.single_apply]
      change _ = (monomial α.1 (1 : Q)).coeff β.1
      rw [coeff_monomial]
      exact if_congr (eq_comm.trans Subtype.ext_iff) rfl rfl
    rw [e1]
    exact h1 _ (h _ (isHomogeneous_monomial _ α.2)) 1
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' Q r
  let ε : κ ≃ W := (Module.Basis.mk li (top.trans sp.ge)).indexEquiv (Pi.basisFun Q W)
  have w949452 : LinearIndependent Q ((r ∘ a) ∘ ε.symm) := li.comp _ ε.symm.injective
  refine ⟨W, inferInstance, inferInstance, Subtype.val, fun w => (a (ε.symm w)).1, fun w => (a (ε.symm w)).2,
    of ((r ∘ a) ∘ ε.symm), ?_, fun w => w.2, fun α h => ⟨⟨α, h⟩, rfl⟩, fun P hP => MvPolynomial.ext _ _ fun β => ?_, fun _ _ => rfl, ?_⟩
  · refine (Fintype.card_le_of_injective φ inj).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
  · rw [coeff_sum]
    by_cases hβ : β.degree = t
    · rw [Finset.sum_eq_single (⟨β, hβ⟩ : W) (fun w _ ne => by rw [coeff_monomial, if_neg fun q => ne (Subtype.ext q)])
        (fun h => absurd (Finset.mem_univ _) h), coeff_monomial, if_pos rfl]
    · rw [hP.coeff_eq_zero hβ]
      exact (Finset.sum_eq_zero fun w _ => by rw [coeff_monomial, if_neg fun q => hβ ((congrArg _ q).symm.trans w.2)]).symm
  · refine IsUnit.ne_zero ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ?_))
    exact w949452

end w249175.P.w044580

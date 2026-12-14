import Mathlib
set_option autoImplicit false
namespace w740347.w196953.v461021
open Submodule Finset Filter MvPolynomial
variable {Ω Y R ι ι' : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] {V T : Submodule Ω R} {s : ℕ} {t g : R}
theorem w177876 (S : Finset ι) {f : ι → R} (h : ∀ i, f i ∈ V) (α : ι → ℕ) : ∏ i ∈ S, f i ^ α i ∈ V ^ ∑ i ∈ S, α i := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S _ ih => rw [prod_cons, sum_cons, pow_add]; exact mul_mem_mul (pow_mem_pow V (h i) _) ih
theorem up (h : t ∈ V) {N : ℕ} (k : t ^ N * g ∈ T * V ^ N) (M : ℕ) : t ^ (N + M) * g ∈ T * V ^ (N + M) := by
  rw [pow_add, pow_add, mul_right_comm, ← mul_assoc T]; exact mul_mem_mul k (pow_mem_pow V h M)
variable (T) in
def w856118 (h : t ∈ V) : Submodule Ω R where
  carrier := {g | ∃ N, t ^ N * g ∈ T * V ^ N}
  add_mem' := fun ⟨N, u⟩ ⟨M, v⟩ => ⟨N + M, by rw [mul_add]; exact add_mem (up h u M) (add_comm M N ▸ up h v N)⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun c _ ⟨N, u⟩ => ⟨N, by rw [mul_smul_comm]; exact smul_mem _ c u⟩
theorem w299582 {h : t ∈ V} {a b : R} : a ∈ w856118 1 h → b ∈ w856118 T h → a * b ∈ w856118 T h := fun ⟨N, u⟩ ⟨M, v⟩ => ⟨N + M, by
  rw [pow_add, pow_add, mul_mul_mul_comm, mul_left_comm T]; exact mul_mem_mul (one_mul (V ^ N) ▸ u) v⟩
theorem v122109 (h : t ∈ V) (l : T ≤ V ^ s) (k : ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → t ≠ 0 →
    ∃ a ∈ T, O.valuation t ^ s ≤ O.valuation a) : t ^ s ∈ w856118 T h := by
  obtain rfl | z := eq_or_ne t 0
  · exact ⟨1, by simp⟩
  let B := ((w856118 1 h).toSubalgebra ⟨0, by simp⟩ fun _ _ => w299582).toSubring
  let J : Ideal B :=
    { carrier := {a | a.1 * t ^ s ∈ w856118 T h}
      add_mem' := fun {a b} u v => show (a.1 + b.1) * _ ∈ w856118 T h from (add_mul a.1 b.1 _).symm ▸ add_mem u v
      zero_mem' := show 0 * _ ∈ w856118 T h from (zero_mul (t ^ s)).symm ▸ zero_mem _
      smul_mem' := fun a b u => show a.1 * b.1 * _ ∈ w856118 T h from (mul_assoc a.1 b.1 _).symm ▸ w299582 a.2 u }
  by_contra n
  obtain ⟨O, a, b⟩ := J.image_subset_nonunits_valuationSubring fun e => n (one_mul (t ^ s) ▸ (J.eq_top_iff_one.1 e :))
  obtain ⟨x, m, q⟩ := k O (fun c => a (Subalgebra.algebraMap_mem _ c)) z
  have z := pow_ne_zero s z
  have := O.mem_nonunits_iff.1 (b ⟨⟨x / t ^ s, s, by rw [mul_div_cancel₀ _ z, one_mul]; exact l m⟩,
    ⟨0, by simpa [div_mul_cancel₀ _ z]⟩, rfl⟩)
  rw [← map_pow] at q
  exact q.not_gt ((div_lt_one₀ (O.valuation.pos_iff.2 z)).1 (map_div₀ O.valuation x _ ▸ this))
theorem w814753 [Fintype ι] {x : ι → R} (k : ∀ j, x j ^ s ∈ w856118 T (subset_span ⟨j, rfl⟩ : x j ∈ span Ω (Set.range x))) :
    ∀ᶠ c in atTop, span Ω (Set.range x) ^ (s + c) ≤ T * span Ω (Set.range x) ^ c := by
  classical
  choose N k using k
  obtain ⟨M, l⟩ := Finite.exists_le N
  filter_upwards [eventually_gt_atTop (Fintype.card ι * (s + M))] with c h
  rw [span_pow]
  refine span_le.2 fun a m => ?_
  obtain ⟨f, n, rfl⟩ := Set.mem_pow_iff_prod.1 m
  choose φ m using n
  obtain ⟨j, q⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card φ (n := s + M) (by rw [Fintype.card_fin]; omega)
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le ((add_le_add_right (l j) s).trans q.le)
  have d := card_filter_add_card_filter_not (s := univ) (φ · = j)
  have := Submodule.mul_mem_mul (up (subset_span (Set.mem_range_self j)) (k j) r) (w177876 (V := span Ω (Set.range x)) {i | ¬ φ i = j} (f := f)
    (fun i => subset_span ⟨_, m i⟩) fun _ => 1)
  rw [card_univ, Fintype.card_fin] at d
  rw [mul_assoc T, ← pow_add, ← pow_add, ← card_eq_sum_ones, show N j + r + #{i | ¬ φ i = j} = c by omega] at this
  rw [← prod_filter_mul_prod_filter_not univ (φ · = j), prod_congr rfl fun i u => (m i).symm.trans (congrArg x (mem_filter.1 u).2),
    prod_const, e, add_assoc, add_comm s]
  simp only [pow_one] at this
  exact this
variable [Algebra Y R] [FiniteDimensional Y R]
theorem w881442 {A : Type} [CommRing A] [Algebra A Y] (h : ∀ O : ValuationSubring R, (∀ a, algebraMap Y R (algebraMap A Y a) ∈ O) → g ∈ O) :
    IsIntegral A (Algebra.trace Y R g) := by
  let _ := ((algebraMap Y R).comp (algebraMap A Y)).toAlgebra
  have : IsScalarTower A Y R := .of_algebraMap_eq' rfl
  refine Algebra.isIntegral_trace (by_contra fun n => ?_)
  have : IsIntegrallyClosedIn (integralClosure A R).toSubring R := inferInstanceAs (IsIntegrallyClosedIn (integralClosure A R) R)
  obtain ⟨O, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure A R).toSubring) n
  exact b (h O fun c => a ((integralClosure A R).algebraMap_mem c))
variable [Algebra Ω Y] [IsScalarTower Ω Y R]
theorem w220956 {y : ι → Y} {j : ℕ} (i : AlgebraicIndependent Ω y) (w504903 : IntermediateField.adjoin Ω (Set.range y) = ⊤)
    (h : ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → ∀ γ, 1 ≤ γ → (∀ i, O.valuation (algebraMap Y R (y i)) ≤ γ) →
      O.valuation g ≤ γ ^ j) : Algebra.trace Y R g ∈ span Ω (insert 1 (Set.range y)) ^ j := by
  have sj := fun a => (IntermediateField.mem_adjoin_range_iff Ω y a).1 (w504903.ge trivial)
  have ne : ∀ {Q : MvPolynomial ι Ω}, Q ≠ 0 → aeval y Q ≠ 0 := fun q => (map_ne_zero_iff _ i).2 q
  obtain ⟨P, e⟩ : ∃ P : MvPolynomial ι Ω, aeval y P = Algebra.trace Y R g := by
    let _ := (aeval y : MvPolynomial ι Ω →ₐ[Ω] Y).toAlgebra
    have : FaithfulSMul (MvPolynomial ι Ω) Y := (faithfulSMul_iff_algebraMap_injective _ _).2 i
    have := IsFractionRing.of_field (MvPolynomial ι Ω) Y sj
    refine IsIntegrallyClosed.isIntegral_iff.1 (w881442 fun O k => (O.valuation_le_one_iff _).1 ((h O (fun c => ?_) 1 le_rfl fun i =>
      (O.valuation_le_one_iff _).2 (aeval_X (R := Ω) y i ▸ k (X i))).trans_eq (one_pow j)))
    rw [IsScalarTower.algebraMap_apply Ω Y R, ← aeval_C y]; exact k (C c)
  have d : P.totalDegree ≤ j := by
    obtain rfl | p0 := eq_or_ne P 0
    · simp
    obtain _ | ⟨⟨l⟩⟩ := isEmpty_or_nonempty ι
    · rw [P.eq_C_of_isEmpty, totalDegree_C]; exact j.zero_le
    let A : ValuationSubring Y :=
      { carrier := {a | ∃ P Q : MvPolynomial ι Ω, Q ≠ 0 ∧ P.totalDegree ≤ Q.totalDegree ∧ a = aeval y P / aeval y Q}
        mul_mem' := by
          rintro _ _ ⟨P, Q, a, b, rfl⟩ ⟨P', Q', a', b', rfl⟩
          exact ⟨P * P', Q * Q', mul_ne_zero a a', (totalDegree_mul _ _).trans (by rw [totalDegree_mul_of_isDomain a a']; omega),
            by rw [map_mul, map_mul, div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, one_ne_zero, le_rfl, by simp⟩
        add_mem' := by
          rintro _ _ ⟨P, Q, a, b, rfl⟩ ⟨P', Q', a', b', rfl⟩
          refine ⟨P * Q' + Q * P', Q * Q', mul_ne_zero a a', (totalDegree_add _ _).trans ?_,
            by rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (ne a) (ne a')]⟩
          have := totalDegree_mul P Q'
          have := totalDegree_mul Q P'
          rw [totalDegree_mul_of_isDomain a a']; omega
        zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simp⟩
        neg_mem' := by
          rintro _ ⟨P, Q, a, b, rfl⟩
          exact ⟨-P, Q, a, by rwa [totalDegree_neg], by rw [map_neg, neg_div]⟩
        mem_or_inv_mem' := fun a => by
          obtain ⟨P, Q, rfl⟩ := sj a
          by_cases z : P = 0 ∨ Q = 0
          · exact .inl ⟨0, 1, one_ne_zero, by simp, by rcases z with rfl | rfl <;> simp⟩
          · exact (le_total P.totalDegree Q.totalDegree).imp (fun b => ⟨P, Q, (not_or.1 z).2, b, rfl⟩)
              fun b => ⟨Q, P, (not_or.1 z).1, b, inv_div _ _⟩ }
    have w253539 : y l ≠ 0 := i.ne_zero l
    obtain ⟨⟨_, P', Q, a, b, rfl⟩, q⟩ := IsIntegrallyClosed.isIntegral_iff.1 (w881442 (A := A) (g := (y l ^ j)⁻¹ • g) fun O k => by
      have v0 := O.valuation.pos_iff.2 ((map_ne_zero (algebraMap Y R)).2 w253539)
      have u : ∀ P : MvPolynomial ι Ω, P.totalDegree ≤ 1 → O.valuation (algebraMap Y R (aeval y P)) ≤ O.valuation (algebraMap Y R (y l)) :=
        fun P b => (div_le_one₀ v0).1 (by
          rw [← map_div₀, ← map_div₀, O.valuation_le_one_iff]
          exact k ⟨aeval y P / y l, P, X l, X_ne_zero l, by rwa [totalDegree_X], by rw [aeval_X]⟩)
      rw [← O.valuation_le_one_iff, Algebra.smul_def, map_mul, map_inv₀, map_inv₀, map_pow, map_pow, inv_mul_le_one₀ (pow_pos v0 j)]
      exact h O (fun c => IsScalarTower.algebraMap_apply Ω Y R c ▸ k ⟨_, C c, 1, one_ne_zero, by simp, by simp⟩) _
        (by simpa using u 1 (by simp)) fun i => by simpa using u (X i) (totalDegree_X i).le)
    have w : P * Q = P' * X l ^ j := i (by
      rw [map_smul, ← e, smul_eq_mul, inv_mul_eq_div] at q
      rw [map_mul, map_mul, map_pow, aeval_X]
      exact ((div_eq_div_iff (ne a) (pow_ne_zero j w253539)).1 q).symm)
    have := totalDegree_mul P' (X l ^ j)
    rw [← w, totalDegree_mul_of_isDomain p0 a, totalDegree_X_pow] at this
    omega
  rw [← e, aeval_def, eval₂_eq]
  refine sum_mem fun α m => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((le_totalDegree m).trans d)
  rw [← Algebra.smul_def, pow_add, ← mul_one (∏ i ∈ _, _)]
  exact smul_mem _ _ (mul_mem_mul (w177876 _ (fun i => subset_span (.inr ⟨i, rfl⟩)) α)
    (by simpa only [one_pow] using pow_mem_pow _ (subset_span (Set.mem_insert (1 : Y) (Set.range y))) r))
end w740347.w196953.v461021

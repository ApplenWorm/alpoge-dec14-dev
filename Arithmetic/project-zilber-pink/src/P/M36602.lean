import Mathlib
set_option autoImplicit false
noncomputable section
namespace w399838.M.w658096
open MvPolynomial Finset

abbrev Q := algebraicClosure ℚ ℂ
variable {κ ι : Type} {k : IntermediateField ℚ ℂ} {P P' : MvPolynomial κ ℂ} {w y ξ : κ → ℂ}
def v858588 (φ : ℂ →ₗ[k] k) (P : MvPolynomial κ ℂ) : MvPolynomial κ k := ∑ m ∈ P.support, monomial m (φ (P.coeff m))
theorem w236433 (φ : ℂ →ₗ[k] k) (h : ∀ i, y i ∈ k) (P : MvPolynomial κ ℂ) : aeval y (v858588 φ P) = φ (eval y P) := by
  rw [v858588, eval_eq, map_sum, map_sum, AddSubmonoidClass.coe_finset_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, mul_comm (P.coeff m), show _ * P.coeff m = (⟨_, prod_mem fun i _ => pow_mem (h i) (m i)⟩ : k) • P.coeff m from rfl, map_smul]
  exact mul_comm _ _
theorem den (h : eval w P ≠ 0) : ∃ φ : ℂ →ₗ[k] k, aeval w (v858588 φ P) ≠ 0 := not_forall.1 fun z => h (by
  classical
  let b := Module.Free.chooseBasis k ℂ
  rw [← sum_eq_zero (s := P.support.biUnion fun m => (b.repr (P.coeff m)).support) fun a _ => mul_eq_zero_of_left (z (b.coord a)) (b a), eval_eq]
  simp only [v858588, map_sum, sum_mul, aeval_monomial, mul_right_comm _ _ (b _)]
  rw [sum_comm]
  refine sum_congr rfl fun m u => ?_
  rw [← sum_mul]
  refine congrArg (· * _) ((b.linearCombination_repr _).symm.trans ?_)
  exact Finsupp.sum_of_support_subset _ (subset_biUnion_of_mem (fun m => (b.repr (P.coeff m)).support) u) _ fun _ _ => map_zero _)
theorem w284116 (V : ValuationSubring ℂ) (l : ∀ a ∈ k, a ∈ V) {a : ℂ} (h : a ≠ 0) :
    ∃ φ : ℂ →ₗ[k] k, φ a ≠ 0 ∧ ∀ b, φ b ≠ 0 → V.valuation a ≤ V.valuation b := by
  let L : Submodule k ℂ := ⟨⟨⟨{b | V.valuation b < V.valuation a}, V.valuation.map_add_lt⟩, (map_zero _).trans_lt ((V.valuation.pos_iff).2 h)⟩,
    fun c b u => ((map_mul V.valuation c.1 b).trans_le (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (l _ c.2)))).trans_lt u⟩
  obtain ⟨φ, a1, a2⟩ := L.exists_dual_map_eq_bot_of_notMem (x := a) (lt_irrefl (V.valuation a)) inferInstance
  exact ⟨φ, a1, fun b u => not_lt.1 fun z => u (a2.le ⟨b, z, rfl⟩)⟩
theorem w168800 {c : κ →₀ ℕ} : eval w (monomial c 1) ≠ 0 ↔ ∀ i ∈ c.support, w i ≠ 0 := by
  rw [eval_monomial, one_mul, Finsupp.prod, prod_ne_zero_iff]
  exact forall₂_congr fun i u => pow_ne_zero_iff (Finsupp.mem_support_iff.1 u)
theorem w384715 (h : ∀ m, P.coeff m ∈ k) : ∃ P₀ : MvPolynomial κ k, ∀ w, eval w P = aeval w P₀ := ⟨∑ m ∈ P.support, monomial m ⟨_, h m⟩, fun w => by
  rw [eval_eq, map_sum]; exact sum_congr rfl fun m _ => by rw [aeval_monomial]; rfl⟩
def v749107 (w : κ → ℂ) (t : ℂ) : (κ × Unit) ⊕ Unit → ℂ := Sum.elim (w ·.1) fun _ => t
theorem v784864 (h : ∀ i, y i ∈ Q) {P : MvPolynomial ((κ × Unit) ⊕ Unit) Q} {s t : ℂ} (a : aeval (v749107 y s) P = 0) (b : aeval (v749107 y t) P ≠ 0) : s ∈ Q := by
  have e : ∀ t, Polynomial.aeval t (aeval (Sum.elim (fun p => Polynomial.C (⟨y p.1, h _⟩ : Q)) fun _ => Polynomial.X) P) = aeval (v749107 y t) P :=
    fun t => (comp_aeval_apply _ _ P).trans (congrArg (aeval · P) (funext fun i => by cases i <;> simp [v749107]))
  exact mem_algebraicClosure_iff.2 (IsAlgebraic.restrictScalars ℚ (⟨_, fun z => b (by rw [← e, z, map_zero]), (e s).trans a⟩ : IsAlgebraic Q s))
theorem spec {B : Type} [CommRing B] [Algebra Q B] (z : κ → B) (a b : B) (P : MvPolynomial ((κ × Unit) ⊕ Unit) Q) :
    ∃ (N : ℕ) (H : B), ∀ e : B →ₐ[Q] ℂ, e b ≠ 0 → e H = e b ^ N * aeval (v749107 (fun i => e (z i)) (e a / e b)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, algebraMap _ _ c, fun e _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨⟨N, H, h⟩, N', H', h'⟩ := And.intro hp hq
    exact ⟨N + N', H * b ^ N' + H' * b ^ N, fun e u => by simp only [map_add, map_mul, map_pow, h e u, h' e u]; ring⟩
  | mul_X p i hp =>
    obtain ⟨N, H, h⟩ := hp
    cases i with
    | inl i => exact ⟨N, H * z i.1, fun e u => by rw [map_mul, map_mul, h e u, aeval_X, mul_assoc]; rfl⟩
    | inr i => exact ⟨N + 1, H * a, fun e u => by
        rw [map_mul, map_mul, h e u, aeval_X, show v749107 _ _ (.inr i) = e a / e b from rfl]; field_simp; ring⟩
variable [Fintype κ]
theorem hom [DecidableEq κ] {j : ℕ} {c : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (fun i => s * w i) P = s ^ j * c) :
    c = ∑ m : finsuppAntidiag (univ : Finset κ) j, P.coeff m * ∏ i, w i ^ m.1 i := by
  have := congrArg (Polynomial.coeff · j) (Polynomial.eq_of_infinite_eval_eq (Polynomial.monomial j c)
    (∑ m ∈ P.support, Polynomial.monomial (∑ i, m i) (P.coeff m * ∏ i, w i ^ m i)) ((Set.finite_singleton 0).infinite_compl.mono fun s u => by
      simp only [Set.mem_setOf, Polynomial.eval_finset_sum, Polynomial.eval_monomial, mul_comm c, ← h s u, eval_eq', mul_pow, prod_mul_distrib,
        prod_pow_eq_pow_sum]
      exact sum_congr rfl fun _ _ => by ring))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, if_true, ← sum_filter] at this
  rw [this, sum_coe_sort _ fun m => P.coeff m * ∏ i, w i ^ m i]
  exact sum_subset (fun m u => mem_finsuppAntidiag.2 ⟨(mem_filter.1 u).2, subset_univ _⟩) fun m u z => mul_eq_zero_of_left
    (notMem_support_iff.1 fun a => z (mem_filter.2 ⟨a, (mem_finsuppAntidiag.1 u).1⟩)) _
theorem box [DecidableEq κ] (j : ℕ) : (∀ (m : finsuppAntidiag (univ : Finset κ) j) i, m.1 i ≤ j) ∧
    Fintype.card (finsuppAntidiag (univ : Finset κ) j) ≤ (j + 1) ^ Fintype.card κ := by
  have a : ∀ (m : finsuppAntidiag (univ : Finset κ) j) i, m.1 i ≤ j := fun m i =>
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (mem_finsuppAntidiag.1 m.2).1
  exact ⟨a, (Fintype.card_le_of_injective (fun m i => (⟨_, Nat.lt_succ_of_le (a m i)⟩ : Fin (j + 1))) fun m m' e =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans_eq (by simp)⟩
theorem w361913 (w : κ → ℂ) : ∃ k : IntermediateField ℚ ℂ, Q ≤ k ∧ (∀ i, w i ∈ k) ∧ {t | ∀ V : ValuationSubring ℂ, (∀ a ∈ k, a ∈ V) → t ∈ V}.Countable := by
  have c0 : ((Q : Set ℂ) ∪ Set.range w).Countable :=
    ((Algebraic.countable ℚ ℂ).mono fun x h => mem_algebraicClosure_iff.1 h).union (Set.countable_range w)
  have c : Countable (IntermediateField.adjoin ℚ ((Q : Set ℂ) ∪ Set.range w)) := Cardinal.mk_le_aleph0_iff.1
    ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans (max_le (max_le Cardinal.mk_le_aleph0 c0.le_aleph0) le_rfl))
  refine ⟨.adjoin ℚ ((Q : Set ℂ) ∪ Set.range w), fun a u => IntermediateField.subset_adjoin _ _ (.inl u),
    fun i => IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩), ?_⟩
  generalize IntermediateField.adjoin ℚ ((Q : Set ℂ) ∪ Set.range w) = k at c
  have : Countable (Subring.closure (k : Set ℂ)) :=
    (Set.inclusion_injective (Subring.closure_le (t := k.toSubalgebra.toSubring).2 Set.Subset.rfl : _ ⊆ (k : Set ℂ))).countable
  refine (Algebraic.countable (Subring.closure (k : Set ℂ)) ℂ).mono fun t h => IsIntegral.isAlgebraic ?_
  exact (iInf_valuationSubring_superset (s := (k : Set ℂ))).le (Subring.mem_iInf.2 fun V => h V.1 V.2)

variable {Y : (κ → ℂ) → Prop} {χ : Finset (κ →₀ ℕ)}
  (p : ∀ w, Y w ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧ ∀ P : MvPolynomial κ Q, aeval ξ P = 0 → aeval w P = 0)
include p
theorem w403806 (a : Y w) (a' : Y y) (h : eval w P ≠ 0) (h' : eval y P' ≠ 0) : ∃ x, Y x ∧ (∀ i, x i ∈ Q) ∧ eval x P ≠ 0 ∧ eval x P' ≠ 0 := by
  have : IsAlgClosed Q := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨φ, u⟩ := den (k := Q) h
  obtain ⟨φ', u'⟩ := den (k := Q) h'
  obtain ⟨⟨c, c1, c2⟩, b⟩ := (p w).1 a
  have m : ∀ x : κ → ℂ, aeval x (monomial c (1 : Q)) = eval x (monomial c 1) := fun x => by rw [aeval_monomial, eval_monomial, map_one]
  have n : monomial c 1 * (v858588 φ P * v858588 φ' P') ∉ vanishingIdeal Q (zeroLocus Q (RingHom.ker (aeval (R := Q) ξ))) := by
    rw [vanishingIdeal_zeroLocus_eq_radical, (RingHom.ker_isPrime _).radical, RingHom.mem_ker, map_mul, map_mul]
    exact mul_ne_zero (mt (b _) (m w ▸ w168800.2 c2)) (mul_ne_zero (mt (b _) u) (mt (((p y).1 a').2 _) u'))
  obtain ⟨x, n⟩ := not_forall.1 n
  obtain ⟨x1, n⟩ := Classical.not_imp.1 n
  have e : ∀ P, aeval (fun i => (x i : ℂ)) P = 0 ↔ aeval x P = 0 := fun P : MvPolynomial κ Q =>
    (aeval_algebraMap_apply ℂ x P).congr_left.trans (map_eq_zero _)
  rw [← e, map_mul, map_mul, m, w236433 φ fun i => (x i).2, w236433 φ' fun i => (x i).2] at n
  exact ⟨_, (p _).2 ⟨⟨c, c1, w168800.1 (left_ne_zero_of_mul n)⟩, fun P z => (e P).2 (x1 P z)⟩, fun i => (x i).2,
    fun z => n (by simp [z]), fun z => n (by simp [z])⟩
variable [Fintype ι] {v : ι → MvPolynomial κ ℂ} (nz : ∀ w, Y w → ∃ i, eval w (v i) ≠ 0)
include nz
theorem w897614 {c : κ →₀ ℕ} (h : c ∈ χ) : ∃ (N : ℕ) (μ : ι → MvPolynomial κ ℂ), ∀ w, Y w → ∑ i, eval w (μ i) * eval w (v i) = eval w (monomial c 1) ^ N := by
  have e : ∀ (w : κ → ℂ) P, eval w (map (algebraMap Q ℂ) P) = aeval w P := fun w P => eval_map _ _ _
  obtain ⟨N, u⟩ := (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span (Set.range v) ⊔ (RingHom.ker (aeval (R := Q) ξ)).map
    (map (algebraMap Q ℂ)))).le (show monomial c 1 ∈ _ from fun w z => by_contra fun n => (nz w ((p w).2 ⟨⟨c, h, w168800.1 n⟩, fun P a =>
      (e w P).symm.trans (z _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ a)))⟩)).elim fun i b => b (z _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))))
  obtain ⟨a, a1, b, w747348, u⟩ := Submodule.mem_sup.1 u
  obtain ⟨μ, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 a1
  refine ⟨N, μ, fun w z => ?_⟩
  rw [← map_pow, ← u, map_add, show eval w b = 0 from (Ideal.map_le_iff_le_comap (K := RingHom.ker (eval w))).2
    (fun P a => (e w P).trans (((p w).1 z).2 P a)) w747348]
  simp
theorem w576462 {l : ι} (H : ∀ x, Y x → (∀ i, x i ∈ Q) → eval x (P * v l) ≠ 0 → ∀ i, eval x (v i) / eval x (v l) ∈ Q) (a : Y y) (ay : ∀ i, y i ∈ Q)
    (a1 : eval y (v l) = 1) (a2 : eval y P ≠ 0) (b : Y w) (q : Q ≤ k) (w202979 : ∀ i, w i ∈ k) (V : ValuationSubring ℂ) (w806917 : ∀ a ∈ k, a ∈ V) (i : ι) :
    eval w (v i) ∈ V := by_contra fun n => by
  obtain ⟨φ, f1, f2⟩ := w284116 V w806917 (a := eval w (v i)) fun z => n (z ▸ zero_mem V)
  obtain ⟨⟨c, c1, c2⟩, -⟩ := (p y).1 a
  obtain ⟨N, μ, e⟩ := w897614 p nz c1
  have m0 := pow_ne_zero N (w168800.2 c2)
  obtain ⟨ψ, g1, g2⟩ := w284116 (k := Q) V (fun a u => w806917 a (q u)) m0
  have m : ∀ x : κ → ℂ, (∀ i, x i ∈ Q) → eval x (monomial c 1) ^ N ∈ k := fun x u => pow_mem (by
    rw [eval_monomial, one_mul]; exact prod_mem fun i _ => pow_mem (q (u i)) _) N
  have E : ∀ x, Y x → (∀ i, x i ∈ Q) → eval x (P * v l) ≠ 0 → eval x (∑ i, map (algebraMap Q ℂ) (v858588 ψ (μ i)) * v i) =
      ψ (eval x (monomial c 1) ^ N / eval x (v l)) * eval x (v l) := fun x u u' z => by
    rw [← e x u, sum_div, map_sum, map_sum, AddSubmonoidClass.coe_finset_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, eval_map, ← aeval_def, w236433 ψ u', mul_div_assoc, mul_comm (eval x (μ i)),
      show _ * eval x (μ i) = (⟨_, H x u u' z i⟩ : Q) • eval x (μ i) from rfl, map_smul]
    show _ = _ / _ * _ * _
    rw [mul_right_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul (map_mul (eval x) P _ ▸ z)), mul_comm]
  have w253539 : eval y (P * v l) ≠ 0 := by rwa [map_mul, a1, mul_one]
  obtain ⟨x, x1, w838305, w862646, w023185⟩ := w403806 p (P := map (algebraMap k ℂ) (v858588 φ (v i))) (P' := P * v l * ∑ i, map (algebraMap Q ℂ) (v858588 ψ (μ i)) * v i) b a
    (by rw [eval_map, ← aeval_def, w236433 φ w202979]; exact fun z => f1 (Subtype.ext z)) (by
      rw [map_mul, E y a ay w253539, a1, div_one, mul_one]; exact mul_ne_zero w253539 fun z => g1 (Subtype.ext z))
  rw [map_mul] at w023185
  have z := left_ne_zero_of_mul w023185
  have z' : eval x (v l) ≠ 0 := right_ne_zero_of_mul (map_mul (eval x) P _ ▸ z)
  rw [eval_map, ← aeval_def, w236433 φ fun i => q (w838305 i)] at w862646
  rw [E x x1 w838305 z] at w023185
  obtain ⟨r, hr⟩ := (V.valuation_le_iff _ _).1 (f2 _ (mt (congrArg Subtype.val) w862646))
  obtain ⟨s, hs⟩ := (V.valuation_le_iff _ _).1 (g2 (eval x (monomial c 1) ^ N / eval x (v l)) fun z => w023185 (by rw [z]; simp))
  refine n ?_
  have : eval x (v l) = s * (eval x (monomial c 1) ^ N / eval y (monomial c 1) ^ N) := by
    rw [← mul_div_assoc, eq_div_iff m0, ← hs]; field_simp
  rw [← hr, ← div_mul_cancel₀ (eval x (v i)) z']
  exact mul_mem r.2 (mul_mem (w806917 _ (q (H x x1 w838305 z i))) (this ▸ mul_mem s.2 (w806917 _ (div_mem (m x w838305) (m y ay)))))
end w399838.M.w658096

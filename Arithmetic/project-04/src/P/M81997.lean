import P.M38759
import P.M21288
import P.M55610

set_option autoImplicit false
noncomputable section
namespace w803620.w185610
open w740347.w196953.J Submodule Set Filter
variable {Ω R κ ι : Type} [Field Ω] [Field R] [Algebra Ω R]

theorem w804227 (O : ValuationSubring R) [DecidablePred (· ∉ O)] {W T : Finset R} (h : T ⊆ W) :
    O.valuation (∏ w ∈ T, w) ≤ O.valuation (∏ w ∈ W.filter (· ∉ O), w) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not T (· ∉ O), map_mul, map_prod, map_prod, map_prod]
  refine (mul_le_of_le_one_right' (Finset.prod_le_one fun w m => ?_)).trans
    (Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset_filter _ h) fun w m _ => ?_)
  · exact (O.valuation_le_one_iff w).2 (not_not.1 (Finset.mem_filter.1 m).2)
  · exact (not_le.1 fun k => (Finset.mem_filter.1 m).2 ((O.valuation_le_one_iff w).1 k)).le

theorem v185148 {z : ι → R} {Z : Submodule Ω R} (h1 : 1 ∈ Z) (hz : ∀ i, z i ∈ Z) (P : MvPolynomial ι Ω) :
    ∀ᶠ l in atTop, MvPolynomial.aeval z P ∈ Z ^ l := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine .of_forall fun l => ?_
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ← one_pow l]
    exact smul_mem _ _ (pow_mem_pow Z h1 l)
  | add p q hp hq => filter_upwards [hp, hq] with l a b; rw [map_add]; exact add_mem a b
  | mul_X p i hp =>
    obtain ⟨l, h⟩ := eventually_atTop.1 hp
    refine eventually_atTop.2 ⟨l + 1, fun n k => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [map_mul, MvPolynomial.aeval_X, pow_succ]
    exact mul_mem_mul (h n (by omega)) (hz i)

theorem den {z : ι → R} {Z : Submodule Ω R} (h1 : 1 ∈ Z) (hz : ∀ i, z i ∈ Z) (w504903 : IntermediateField.adjoin Ω (range z) = ⊤) {M : ℕ} (x : Fin M → R) :
    ∃ d ≠ 0, ∀ᶠ l in atTop, ∀ i, d * x i ∈ Z ^ l := by
  have : ∀ a : R, ∃ P Q : MvPolynomial ι Ω, MvPolynomial.aeval z Q ≠ 0 ∧ MvPolynomial.aeval z Q * a = MvPolynomial.aeval z P := fun a => by
    obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_range_iff Ω z a).1 (w504903.ge trivial)
    by_cases q : MvPolynomial.aeval z Q = 0
    · exact ⟨0, 1, by simp, by simp [e, q]⟩
    · exact ⟨P, Q, q, by rw [e, mul_div_cancel₀ _ q]⟩
  choose P Q q e using this
  refine ⟨MvPolynomial.aeval z (∏ i, Q (x i)), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => q _, eventually_all.2 fun i => ?_⟩
  obtain ⟨C, c⟩ := Finset.dvd_prod_of_mem (fun i => Q (x i)) (Finset.mem_univ i)
  rw [c, map_mul, mul_right_comm, e, ← map_mul]
  exact v185148 h1 hz _

theorem w848355 {S V M : Submodule Ω R} {q N₀ : ℕ} (h : ∀ N ≥ N₀, S * V ^ (N + q) ≤ M * V ^ N) (l : ℕ) : S ^ l * V ^ (N₀ + l * q) ≤ M ^ l * V ^ N₀ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_assoc, add_mul, one_mul, ← add_assoc, pow_succ' M, mul_assoc]
    refine (mul_le_mul' le_rfl (h _ (Nat.le_add_right _ _))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl ih

variable [Fintype κ] [DecidableEq κ]

theorem w597183 (A : Matrix (Option κ) (Option κ) R) (h : ∀ a, A (some a) none = 0) : A.det = (A.submatrix some some).det * A none none := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm,
    show A.submatrix (Equiv.optionEquivSumPUnit.{0} κ).symm (Equiv.optionEquivSumPUnit.{0} κ).symm =
      Matrix.fromBlocks (A.submatrix some some) 0 (Matrix.of fun _ b => A none (some b)) (Matrix.of fun _ _ => A none none) from
        Matrix.ext fun a b => by rcases a with a | a <;> rcases b with b | b <;> simp [h],
    Matrix.det_fromBlocks_zero₁₂]
  exact congrArg _ (Matrix.det_unique _)

theorem w367182 (D : κ → Derivation Ω R R) {t : R} (t0 : t ≠ 0) (u : κ → R) :
    (Matrix.of fun a b : Option κ => a.elim (t * b.elim 1 u) fun a => D a (t * b.elim 1 u)).det = t ^ (Fintype.card κ + 1) * w707046 D u := by
  let B : Matrix (Option κ) (Option κ) R := Matrix.of fun a b => a.elim (b.elim 1 u) fun a => D a (b.elim 1 u)
  have e : B.det = w707046 D u := (w597183 B fun a => (D a).map_one_eq_zero).trans (mul_one _)
  rw [← e, ← Fintype.card_option, ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun a => a.elim 0 fun a => D a t / t) none rfl fun a b => ?_
  rcases a with _ | a
  · show t * _ = t * b.elim 1 u + 0 * _
    rw [zero_mul, add_zero]
  · show D a (t * _) = t * D a (b.elim 1 u) + D a t / t * (t * b.elim 1 u)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ t0, mul_comm (D a t)]

omit [Fintype κ] [DecidableEq κ] in
theorem w524305 (J : (κ → R) → R) {W : Finset R} {M m q : ℕ} {x : Fin M → R} {A : Submodule Ω R}
    (hA : ∀ t u, t ≠ 0 → (∀ o : Option κ, t * o.elim 1 u ∈ range x) → t ^ q * J u ∈ A) (hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∏ w ∈ T, w = a) {s : R}
    (h : ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → ∃ (u : κ → R) (a : R), a * J u ^ m = s ∧ (a ∈ O ∧ a ∈ W) ∧ ∀ i, u i ∈ O ∧ u i ∈ W) :
    ∀ᶠ N in atTop, span Ω {s} * span Ω (range x) ^ (N + m * q) ≤ A ^ m * span Ω (range x) ^ N := by
  classical
  let T := span Ω (range x) ^ (m * q + 1) ⊓ (A ^ m * span Ω (range x)).comap (LinearMap.mulLeft Ω s)
  have a := w740347.w196953.v461021.w814753 (T := T) (s := m * q + 1) (x := x) fun j => w740347.w196953.v461021.v122109 _ inf_le_left fun O o _ => by
    obtain ⟨u, a, e, ha, hu⟩ := h O o
    obtain ⟨T', t1, t2⟩ := (hx _).1 (mem_range_self j)
    set t := ∏ w ∈ W.filter (· ∉ O), w with ht
    have t0 : t ≠ 0 := Finset.prod_ne_zero_iff.2 fun w k z => (Finset.mem_filter.1 k).2 (z ▸ O.zero_mem)
    have r1 : t ∈ range x := (hx _).2 ⟨_, Finset.filter_subset _ _, rfl⟩
    have r2 : ∀ w, w ∈ O ∧ w ∈ W → t * w ∈ range x := fun w k => (hx _).2 ⟨insert w (W.filter (· ∉ O)),
      Finset.insert_subset k.2 (Finset.filter_subset _ _), by rw [Finset.prod_insert fun l : w ∈ W.filter (· ∉ O) => (Finset.mem_filter.1 l).2 k.1, mul_comm]⟩
    have w080042 : ∀ o : Option κ, t * o.elim 1 u ∈ range x := fun o => by
      rcases o with _ | i
      · exact (mul_one t).symm ▸ r1
      · exact r2 _ (hu i)
    have w773159 := hA t u t0 w080042
    refine ⟨t ^ (m * q + 1), ⟨pow_mem_pow _ (subset_span r1) _, ?_⟩, ?_⟩
    · show s * t ^ (m * q + 1) ∈ A ^ m * span Ω (range x)
      rw [show s * t ^ (m * q + 1) = (t ^ q * J u) ^ m * (t * a) by rw [← e]; ring]
      exact mul_mem_mul (pow_mem_pow _ w773159 m) (subset_span (r2 a ha))
    · rw [map_pow, ← t2]
      exact pow_le_pow_left' (w804227 O t1) _
  obtain ⟨c, a⟩ := eventually_atTop.1 a
  refine eventually_atTop.2 ⟨c + 1, fun n k => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [show n + 1 + m * q = m * q + 1 + n by omega, pow_succ' (span Ω (range x)) n, ← mul_assoc]
  refine (mul_le_mul' le_rfl (a n (by omega))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul' (mul_le.2 fun b hb v w573381 => ?_) le_rfl
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hb
  rw [smul_mul_assoc]
  exact smul_mem _ _ w573381.2

omit [DecidableEq κ] in
theorem v537254 (J : (κ → R) → R) {m q : ℕ} (m0 : 0 < m) (A : ∀ M, (Fin M → R) → Submodule Ω R)
    (hA : ∀ M x t u, t ≠ 0 → (∀ o : Option κ, t * o.elim 1 u ∈ range x) → t ^ q * J u ∈ A M x) (y : κ → R) {Z₀ : Finset R}
    (w512847 : IntermediateField.adjoin Ω (Z₀ : Set R) = ⊤) {g : R} (w586492 : g ≠ 0) (reg : ∀ (j : Option Z₀) (O : ValuationSubring R), (∀ c, algebraMap Ω R c ∈ O) →
      ∃ u : κ → R, (∀ i, u i ∈ O) ∧ O.valuation (g * j.elim 1 Subtype.val) ≤ 1 * O.valuation (J u) ^ m) :
    ∃ (M : ℕ) (x : Fin M → R) (θ : R) (e N : ℕ), insert 1 (range y) ⊆ range x ∧ IntermediateField.adjoin Ω (range x) = ⊤ ∧ θ ≠ 0 ∧ 0 < e ∧
      span Ω {θ} * span Ω (range x) ^ (N + e * q + 1) ≤ A M x ^ e * span Ω (range x) ^ N := by
  classical
  let z : Z₀ → R := Subtype.val
  have w504903 : IntermediateField.adjoin Ω (range z) = ⊤ := by rw [← w512847]; exact congrArg _ Subtype.range_coe
  let z' : Option Z₀ → R := fun o => o.elim 1 z
  have cp : ∀ j, ∃ U : Finset ((κ → R) × R), ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → ∃ p ∈ U, p.2 * J p.1 ^ m = g * z' j ∧ p.2 ∈ O ∧ ∀ i, p.1 i ∈ O := fun j =>
    w740347.Val.w115587 (k := Ω) (fun (p : (κ → R) × R) O => p.2 * J p.1 ^ m = g * z' j ∧ p.2 ∈ O ∧ ∀ i, p.1 i ∈ O) fun O o => by
      obtain ⟨u, k, l⟩ := reg j O o
      rw [one_mul, ← map_pow] at l
      obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
      exact ⟨(u, a), insert a.1 (range u), (finite_range u).insert _, insert_subset a.2 (range_subset_iff.2 k),
        fun O' t => ⟨e, t (mem_insert _ _), fun i => t (mem_insert_of_mem _ (mem_range_self i))⟩⟩
  choose U hU using cp
  obtain ⟨W, w247127, w187560, w850106⟩ : ∃ W : Finset R, (∀ i, y i ∈ W) ∧ (∀ i, z i ∈ W) ∧ ∀ j, ∀ p ∈ U j, p.2 ∈ W ∧ ∀ i, p.1 i ∈ W := by
    refine ⟨Finset.univ.image y ∪ (Z₀ ∪ Finset.univ.biUnion fun j => (U j).biUnion fun p => insert p.2 (Finset.univ.image p.1)),
      fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      fun i => Finset.mem_union_right _ (Finset.mem_union_left _ i.2), fun j p k => ?_⟩
    have : ∀ a ∈ insert p.2 (Finset.univ.image p.1), a ∈ Finset.univ.image y ∪ (Z₀ ∪ Finset.univ.biUnion fun j => (U j).biUnion fun p =>
        insert p.2 (Finset.univ.image p.1)) := fun a l => Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_biUnion.2 ⟨p, k, l⟩⟩))
    exact ⟨this _ (Finset.mem_insert_self _ _), fun i => this _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  obtain ⟨M, x, -, w949345⟩ := (W.powerset.image fun T => ∏ w ∈ T, w).finite_toSet.fin_param
  have hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∏ w ∈ T, w = a := fun a => by
    rw [w949345, Finset.mem_coe, Finset.mem_image]
    simp only [Finset.mem_powerset]
  have x1 : ∀ w ∈ W, w ∈ range x := fun w k => (hx w).2 ⟨{w}, Finset.singleton_subset_iff.2 k, Finset.prod_singleton _ _⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun j => w524305 J (hA M x) hx (m := m) (s := g * z' j) fun O o =>
    let ⟨p, k, e, a, b⟩ := hU j O o
    ⟨p.1, p.2, e, ⟨a, (w850106 j p k).1⟩, fun i => ⟨b i, (w850106 j p k).2 i⟩⟩)
  have hS : ∀ n ≥ N, span Ω {g} * span Ω (range z') * span Ω (range x) ^ (n + m * q) ≤ A M x ^ m * span Ω (range x) ^ n := fun n k => by
    rw [show span Ω (range z') = ⨆ j, span Ω {z' j} from span_range_eq_iSup, Submodule.mul_iSup, Submodule.iSup_mul]
    refine iSup_le fun j => ?_
    rw [span_mul_span, singleton_mul_singleton]
    exact hN n k j
  obtain ⟨d, d0, hd⟩ := den (Z := span Ω (range z')) (subset_span ⟨none, rfl⟩) (fun i => subset_span ⟨some i, rfl⟩) w504903 x
  obtain ⟨l, hl, w702372⟩ := (hd.and (eventually_gt_atTop 0)).exists
  refine ⟨M, x, g ^ l * d, m * l, N, insert_subset ((hx 1).2 ⟨∅, Finset.empty_subset _, Finset.prod_empty⟩) (range_subset_iff.2 fun i => x1 _ (w247127 i)),
    top_le_iff.1 (w504903.ge.trans (IntermediateField.adjoin.mono _ _ _ (range_subset_iff.2 fun i => x1 _ (w187560 i)))),
    mul_ne_zero (pow_ne_zero l w586492) d0, Nat.mul_pos m0 w702372, ?_⟩
  rw [pow_succ', ← mul_assoc, pow_mul (A M x), mul_comm m l, mul_assoc l m]
  refine (mul_le_mul' ?_ le_rfl).trans (w848355 hS l)
  rw [mul_pow, span_mul_span]
  refine span_le.2 ?_
  rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
  show g ^ l * d * x i ∈ span Ω {g} ^ l * span Ω (range z') ^ l
  rw [mul_assoc]
  exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self g) l) (hl i)
end w803620.w185610

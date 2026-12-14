module

public import P.M64412

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w086414

variable {k : Type} [Field k]

@[simp] theorem w982457 (f g : k[X]) : w465446 OnePoint.infty f g = f := rfl
@[simp] theorem w203885 (v : k) (f g : k[X]) : w465446 (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem w164349 (D : ℕ) (q : k[X]) : w698702 OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem w430180 (v : k) (D : ℕ) (q : k[X]) : w698702 (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem w498229 (f g : k[X]) : f.natDegree ≤ w555703 f g := le_max_left _ _
theorem w478139 (f g : k[X]) : g.natDegree ≤ w555703 f g := le_max_right _ _

theorem w401240 (l : OnePoint k) (f g : k[X]) : (w465446 l f g).natDegree ≤ w555703 f g := by
  induction l using OnePoint.rec with
  | infty => exact w498229 f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (w478139 f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (w498229 f g)

theorem w423971 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, w698702 v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, w698702 v D q ≤ ∑ v ∈ insert OnePoint.infty S, w698702 v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ w573381 => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero w573381)
  have h₂ : ∑ v ∈ S, w698702 v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, w164349] at h₁
  have := card_roots' q
  omega

theorem w920478 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) : w698702 v D q ≤ D := by
  simpa using w423971 hq hD {v}

theorem w135883 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem w978745 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    w698702 v (n * D) (q ^ n) = n * w698702 v D q := by
  induction v using OnePoint.rec with
  | infty => rw [w164349, w164349, natDegree_pow, Nat.mul_sub]
  | coe v => exact w135883 hq v n

theorem w352805 (f g : k[X]) (n : ℕ) : w555703 (f ^ n) (g ^ n) = n * w555703 f g := by
  rw [w555703, w555703, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

theorem w653478 {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : w465446 l f g = 0) :
    w555703 f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [w555703, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [w555703]
    omega

theorem w917921 {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : w465446 l f g = 0)
    (hl' : w465446 l' f g = 0) : l = l' := by
  have w713276 : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ w713276
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ w713276
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => w713276 ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

theorem w644978 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : w465446 l f g ≠ 0) :
    w161648 a b l f g = min (a : ℤ) (2 * w698702 b (w555703 f g) (w465446 l f g) - a) := ite_eq_right hl

theorem w534092 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : w161648 a b l f g ≤ a := by
  unfold w161648
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem w680902 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : w555703 f g = 0) : w203314 (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, w161648 a v v f g ≤ (if w465446 v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with w573381
    · linarith [w534092 a v v f g]
    · have := w920478 w573381 (w401240 v f g) v
      rw [w644978 a v v w573381]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => w465446 v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v w573381 w hw =>
      w917921 h (Finset.mem_filter.1 w573381).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have w439582 : ((N.filter fun v => w465446 v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [w203314, w057002, id, hD]
  nlinarith

theorem w078253 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) :
    w203314 (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * w698702 v (w555703 f g) (w465446 v f g) - a) - 2 * w555703 f g := by
  simp only [w203314, w057002, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => w644978 a v v fun e => hD (w653478 h e)

theorem w222976 {f g : k[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) (v : OnePoint k) :
    w698702 v (w555703 f g) (w465446 v f g) ≤ w555703 f g :=
  w920478 (fun e => hD (w653478 h e)) (w401240 v f g) v

theorem w669598 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) :
    w203314 (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * w555703 f g - a) - 2 * w555703 f g := by
  rw [w078253 a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := w222976 h hD v
  omega

theorem w147958 (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : w203314 (fun _ => a) N f g ≤ 0 := by
  by_cases hD : w555703 f g = 0
  · simpa [h2] using w680902 a N h hD
  · have := w669598 a N h hD
    rw [h2] at this
    omega

end w357961.w080701.w086414

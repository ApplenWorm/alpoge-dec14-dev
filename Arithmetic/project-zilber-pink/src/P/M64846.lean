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
@[simp] theorem w430180 (v : k) (D : ℕ) (q : k[X]) :
    w698702 (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem w498229 (f g : k[X]) : f.natDegree ≤ w555703 f g := le_max_left _ _
theorem w478139 (f g : k[X]) : g.natDegree ≤ w555703 f g := le_max_right _ _

theorem w401240 (l : OnePoint k) (f g : k[X]) :
    (w465446 l f g).natDegree ≤ w555703 f g := by
  cases l with
  | infty => exact w498229 f g
  | coe v =>
    exact (natDegree_sub_le _ _).trans
      (max_le (w478139 f g)
        ((natDegree_C_mul_le v f).trans (w498229 f g)))

private theorem w132256 {q : k[X]} (S : Finset k) :
    ∑ x ∈ S, rootMultiplicity x q ≤ q.natDegree := by
  classical
  calc ∑ x ∈ S, rootMultiplicity x q = ∑ x ∈ S, q.roots.count x := by simp [count_roots]
    _ ≤ ∑ x ∈ S ∪ q.roots.toFinset, q.roots.count x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card q.roots := Multiset.sum_count_eq_card fun x hx => by simp [hx]
    _ ≤ q.natDegree := card_roots' q

theorem w423971 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D)
    (N : Finset (OnePoint k)) :
    ∑ v ∈ N, w698702 v D q ≤ D := by
  classical
  let e : k ↪ OnePoint k := ⟨(↑), OnePoint.coe_injective⟩
  let S : Finset k := N.preimage (↑) OnePoint.coe_injective.injOn
  have hN : N ⊆ insert OnePoint.infty (S.map e) := by
    intro v w573381
    cases v with
    | infty => exact Finset.mem_insert_self _ _
    | coe x => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e (by simpa [S] using w573381))
  calc ∑ v ∈ N, w698702 v D q ≤ ∑ v ∈ insert OnePoint.infty (S.map e), w698702 v D q :=
        Finset.sum_le_sum_of_subset hN
    _ = (D - q.natDegree) + ∑ x ∈ S, rootMultiplicity x q := by
        rw [Finset.sum_insert (by simp [e]), Finset.sum_map]
        rfl
    _ ≤ (D - q.natDegree) + q.natDegree := Nat.add_le_add_left (w132256 S) _
    _ = D := Nat.sub_add_cancel hD

theorem w920478 {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) :
    w698702 v D q ≤ D := by
  simpa using w423971 hq hD {v}

theorem w135883 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← C_1, rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih]
    ring

theorem w978745 {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    w698702 v (n * D) (q ^ n) = n * w698702 v D q := by
  cases v with
  | infty =>
    show n * D - (q ^ n).natDegree = n * (D - q.natDegree)
    rw [natDegree_pow, mul_tsub]
  | coe x => exact w135883 hq x n

theorem w352805 (f g : k[X]) (n : ℕ) : w555703 (f ^ n) (g ^ n) = n * w555703 f g := by
  unfold w555703
  rw [natDegree_pow, natDegree_pow, mul_max_of_nonneg _ _ n.zero_le]

theorem w653478 {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k}
    (hl : w465446 l f g = 0) :
    w555703 f g = 0 := by
  cases l with
  | infty =>
    have hf : f = 0 := hl
    subst hf
    have hg := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
    simp [w555703, hg]
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.mp hl
    subst hg
    have hf := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h.of_mul_right_right)
    have hvf := natDegree_C_mul_le v f
    unfold w555703
    omega

theorem w917921 {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k}
    (hl : w465446 l f g = 0) (hl' : w465446 l' f g = 0) : l = l' := by
  have hinf : ∀ w : k, f = 0 → g - C w * f ≠ 0 := by
    intro w hf hw
    rw [hf, mul_zero, sub_zero] at hw
    rw [hf, hw] at h
    exact not_isUnit_zero (isCoprime_zero_left.mp h)
  cases l with
  | infty =>
    cases l' with
    | infty => rfl
    | coe w => exact absurd hl' (hinf w hl)
  | coe v =>
    cases l' with
    | infty => exact absurd hl (hinf v hl')
    | coe w =>
      have w573381 : g - C v * f = 0 := hl
      have hw : g - C w * f = 0 := hl'
      have hf : f ≠ 0 := fun hf => hinf v hf w573381
      have hC : C v * f = C w * f := by linear_combination hw - w573381
      rw [C_inj.mp (mul_right_cancel₀ hf hC)]

theorem w644978 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : w465446 l f g ≠ 0) :
    w161648 a b l f g = min (a : ℤ) (2 * w698702 b (w555703 f g) (w465446 l f g) - a) := by
  simp only [w161648, hl, ↓reduceIte]

theorem w534092 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : w161648 a b l f g ≤ a := by
  unfold w161648
  split_ifs
  exacts [le_rfl, min_le_left _ _]

theorem w680902 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : w555703 f g = 0) : w203314 (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have w220495 : ∀ v ∈ N,
      w161648 a v v f g ≤ -a + if w465446 v f g = 0 then 2 * (a : ℤ) else 0 := by
    intro v _
    by_cases h0 : w465446 v f g = 0
    · simp only [h0, ↓reduceIte]
      linarith [w534092 a v v f g]
    · simp only [h0, ↓reduceIte]
      rw [w644978 a v v h0, hD]
      have w783849 : w698702 v 0 (w465446 v f g) = 0 :=
        Nat.le_zero.mp (w920478 h0 ((w401240 v f g).trans hD.le) v)
      rw [w783849]
      simp
  have w313712 : (N.filter fun v => w465446 v f g = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy =>
      w917921 h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hsum := Finset.sum_le_sum w220495
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have w220635 : ((N.filter fun v => w465446 v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast w313712
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have w328243 : w203314 (fun _ => a) N f g = ∑ v ∈ N, w161648 a v v f g := by
    simp [w203314, w057002, hD]
  rw [w328243]
  nlinarith

theorem w078253 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : w555703 f g ≠ 0) :
    w203314 (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * w698702 v (w555703 f g) (w465446 v f g) - a) - 2 * w555703 f g := by
  unfold w203314 w057002
  congr 1
  exact Finset.sum_congr rfl fun v _ =>
    w644978 a v v fun h0 => hD (w653478 h h0)

theorem w222976 {f g : k[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) (v : OnePoint k) :
    w698702 v (w555703 f g) (w465446 v f g) ≤ w555703 f g :=
  w920478 (fun h0 => hD (w653478 h h0)) (w401240 v f g) v

theorem w669598 (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : w555703 f g ≠ 0) :
    w203314 (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * w555703 f g - a) - 2 * w555703 f g := by
  rw [w078253 a N h hD]
  have hsum : ∑ v ∈ N, min (a : ℤ) (2 * w698702 v (w555703 f g) (w465446 v f g) - a) ≤
      ∑ v ∈ N, min (a : ℤ) (2 * w555703 f g - a) :=
    Finset.sum_le_sum fun v _ =>
      min_le_min le_rfl (by
        have := w222976 h hD v
        omega)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem w147958 (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : w203314 (fun _ => a) N f g ≤ 0 := by
  by_cases hD : w555703 f g = 0
  · simpa [h2] using w680902 a N h hD
  · have ht := w669598 a N h hD
    simp only [h2, Nat.cast_ofNat] at ht
    linarith [min_le_left (a : ℤ) (2 * w555703 f g - a), min_le_right (a : ℤ) (2 * w555703 f g - a)]

end w357961.w080701.w086414

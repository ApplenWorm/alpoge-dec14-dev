module
public import P.M21198
public import P.M54024

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w883580.v589840
open w357961 w357961.w080701

section Field
variable {k : Type} [Field k]

theorem w188662 {f g : k[X]} (h : IsCoprime f g) {v : OnePoint k}
    (w573381 : w465446 v f g = 0 ∨ w698702 v (w555703 f g) (w465446 v f g) ≠ 0) : w689577 f g v = v := by
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff (w555703 f g) = 0 := by
      rcases w573381 with w573381 | w573381
      · simp only [w086414.w982457] at w573381
        simp [w573381]
      · simp only [w086414.w982457, w086414.w164349] at w573381
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [w689577, v455516, hf]
  | coe v =>
    have w432456 : g.eval v - v * f.eval v = 0 := by
      rcases w573381 with w573381 | w573381
      · simp only [w086414.w203885] at w573381
        have := congrArg (Polynomial.eval v) w573381
        simpa using this
      · simp only [w086414.w203885, w086414.w430180] at w573381
        have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero w573381)).2
        simpa [IsRoot] using hr
    have hf : f.eval v ≠ 0 := by
      intro w029106
      have hg0 : g.eval v = 0 := by rw [w029106, mul_zero, sub_zero] at w432456; exact w432456
      obtain ⟨u, w, huw⟩ := h
      have := congrArg (Polynomial.eval v) huw
      simp [w029106, hg0] at this
    have hg : g.eval v = v * f.eval v := sub_eq_zero.mp w432456
    have hl : w689577 f g (v : OnePoint k) = v455516 (f.eval v) (g.eval v) := rfl
    rw [hl, v455516, if_neg hf, hg, mul_div_assoc, div_self hf, mul_one]

theorem w697399 {f g : k[X]} (h : IsCoprime f g) (a : ℕ) {v : OnePoint k}
    (w573381 : w689577 f g v ≠ v) : w161648 a v v f g = -(a : ℤ) := by
  have h0 : w465446 v f g ≠ 0 := fun h0 => w573381 (w188662 h (Or.inl h0))
  have h1 : w698702 v (w555703 f g) (w465446 v f g) = 0 := by
    by_contra h1
    exact w573381 (w188662 h (Or.inr h1))
  rw [w086414.w644978 a v v h0, h1]
  omega

open Classical in
theorem w529419 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) :
    w203314 a N f g ≤ ∑ v ∈ N with w689577 f g v = v, (a v : ℤ) - ∑ v ∈ N with w689577 f g v ≠ v, (a v : ℤ) -
      2 * w555703 f g := by
  unfold w203314 w057002
  rw [← Finset.sum_filter_add_sum_filter_not N (fun v => w689577 f g v = v)]
  have h1 : ∑ v ∈ N with w689577 f g v = v, w161648 (a v) (id v) (id v) f g ≤
      ∑ v ∈ N with w689577 f g v = v, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => w086414.w534092 _ _ _ _ _
  have h2 : ∑ v ∈ N with ¬ w689577 f g v = v, w161648 (a v) (id v) (id v) f g =
      ∑ v ∈ N with ¬ w689577 f g v = v, -(a v : ℤ) :=
    Finset.sum_congr rfl fun v w573381 => w697399 h (a v) (Finset.mem_filter.mp w573381).2
  rw [h2, Finset.sum_neg_distrib]
  linarith

open Classical in
theorem w135793 (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => w689577 f g v = v).card ≤ w555703 f g + 1 := by
  set D := w555703 f g with w134855
  set q := g - f * X with hq
  have w190203 : q ≠ 0 := sub_ne_zero.mpr hX
  have w162464 := w086414.w498229 f g
  have w003901 := w086414.w478139 f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := by
    intro M hM
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  have w814094 : q.natDegree ≤ D + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
  have w313712 : ∀ v ∈ N.filter fun v => w689577 f g v = v, 1 ≤ w698702 v (D + 1) q := by
    intro v w573381
    have hfix := (Finset.mem_filter.mp w573381).2
    induction v using OnePoint.rec with
    | infty =>
      have hf : f.coeff D = 0 := by
        by_contra hf
        have hl : w689577 f g OnePoint.infty = v455516 (f.coeff D) (g.coeff D) := rfl
        rw [hl, v455516, if_neg hf] at hfix
        exact OnePoint.coe_ne_infty _ hfix
      have w233907 : q.natDegree ≤ D := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro M hM
        obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with w682920 | w682920
        · rw [hcoeff M (by omega), ← w682920, hf, neg_zero]
        · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
      rw [w086414.w164349]
      omega
    | coe v =>
      have hl : w689577 f g (v : OnePoint k) = v455516 (f.eval v) (g.eval v) := rfl
      have hf : f.eval v ≠ 0 := by
        intro w029106
        rw [hl, v455516, if_pos w029106] at hfix
        exact OnePoint.coe_ne_infty _ hfix.symm
      rw [hl, v455516, if_neg hf, OnePoint.coe_eq_coe] at hfix
      have hg : g.eval v = v * f.eval v := (div_eq_iff hf).mp hfix
      rw [w086414.w430180]
      apply Nat.one_le_iff_ne_zero.mpr
      apply Nat.pos_iff_ne_zero.mp
      apply (rootMultiplicity_pos w190203).mpr
      simp [hq, IsRoot, hg, mul_comm]
  calc (N.filter fun v => w689577 f g v = v).card
      = ∑ v ∈ N.filter (fun v => w689577 f g v = v), 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ v ∈ N.filter (fun v => w689577 f g v = v), w698702 v (D + 1) q := Finset.sum_le_sum w313712
    _ ≤ D + 1 := w086414.w423971 w190203 w814094 _

theorem w166091 {f g : k[X]} (h : IsCoprime f g) (hD : w555703 f g = 0) : g ≠ f * X := by
  rintro rfl
  have h1 : IsCoprime f (f * X ^ 1) := by rwa [pow_one]
  have := w086414.w178488 h1
  rw [pow_one] at this
  omega

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem w265666 (f : (ZMod p)[X]) (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]

private theorem w684645 (f g : (ZMod p)[X]) (i : ℕ) : w689577 (f ^ p ^ i) (g ^ p ^ i) = w689577 f g := by
  rw [w265666, w265666, w946338.w066640]

private theorem w140428 {f g : (ZMod p)[X]} (hW : wronskian f g ≠ 0) : 1 ≤ w555703 f g := by
  have := w086414.w159173 hW
  omega

theorem w676938 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) :
    ∃ (r : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ r ∧ g = g₀ ^ p ^ r ∧ IsCoprime f₀ g₀ ∧
      wronskian f₀ g₀ ≠ 0 ∧ 1 ≤ w555703 f₀ g₀ ∧ w555703 f g = p ^ r * w555703 f₀ g₀ ∧ w689577 f g = w689577 f₀ g₀ ∧
      ∀ v, w698702 v (w555703 f g) (w465446 v f g) = p ^ r * w698702 v (w555703 f₀ g₀) (w465446 v f₀ g₀) := by
  obtain ⟨r, f₀, g₀, rfl, rfl, h₀, hW⟩ := w086414.w611715 h hD
  have h1 := w140428 hW
  refine ⟨r, f₀, g₀, rfl, rfl, h₀, hW, h1, w086414.w352805 _ _ _, w684645 _ _ _, ?_⟩
  intro v
  exact w086414.w748946 h₀ (by omega) r v

private theorem w478825 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0)
    (v : OnePoint (ZMod p)) : w465446 v f g ≠ 0 :=
  fun hl => hD (w086414.w653478 h hl)

theorem w919084 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) {r : ℕ}
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (hW : wronskian f₀ g₀ ≠ 0) :
    w203314 a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ((N.card : ℤ) - 2) * p ^ r := by
  have h1 := w140428 hW
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have w795580 := w086414.w352805 f₀ g₀ (p ^ r)
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : w555703 (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by
    rw [w795580]; exact (Nat.mul_pos hpr (by omega)).ne'
  have w051453 := w086414.w715205 hW N
  have w220495 : ∀ v ∈ N, w161648 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ((p ^ r : ℕ) : ℤ) * (w698702 v (w555703 f₀ g₀) (w465446 v f₀ g₀) : ℤ) := by
    intro v _
    simp only [id]
    rw [w086414.w644978 _ _ _ (w478825 hFG hD v),
      w086414.w748946 h (by omega) r v]
    push_cast
    rcases le_total (a v : ℤ) ((p : ℤ) ^ r * (w698702 v (w555703 f₀ g₀) (w465446 v f₀ g₀) : ℤ)) with hc | hc
    · exact (min_le_left _ _).trans hc
    · exact (min_le_right _ _).trans (by linarith)
  unfold w203314 w057002
  have hsum := Finset.sum_le_sum w220495
  rw [← Finset.mul_sum] at hsum
  have w504075 : (∑ v ∈ N, (w698702 v (w555703 f₀ g₀) (w465446 v f₀ g₀) : ℤ)) + 2 ≤ 2 * w555703 f₀ g₀ + N.card := by
    exact_mod_cast w051453
  rw [w795580]
  push_cast at hsum ⊢
  have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ r := by positivity
  nlinarith

theorem w174224 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    (f₀ g₀ : (ZMod p)[X]) :
    w203314 a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ∑ v ∈ N, (a v : ℤ) - 2 * p ^ r * w555703 f₀ g₀ := by
  unfold w203314 w057002
  rw [w086414.w352805]
  have := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    w086414.w534092 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r)
  push_cast
  linarith

theorem w170188 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (h1 : w555703 f₀ g₀ = 1) :
    w203314 a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ∑ v ∈ N, min (a v : ℤ) (2 * p ^ r - a v) - 2 * p ^ r := by
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have w795580 : w555703 (f₀ ^ p ^ r) (g₀ ^ p ^ r) = p ^ r := by
    rw [w086414.w352805, h1, mul_one]
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : w555703 (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [w795580]; exact hpr.ne'
  unfold w203314 w057002
  rw [w795580]
  push_cast
  have w220495 : ∀ v ∈ N, w161648 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      min (a v : ℤ) (2 * (p : ℤ) ^ r - a v) := by
    intro v _
    simp only [id]
    rw [w086414.w644978 _ _ _ (w478825 hFG hD v)]
    have ho := w086414.w222976 hFG hD v
    rw [w795580] at ho
    have ho' : (w698702 v (p ^ r) (w465446 v (f₀ ^ p ^ r) (g₀ ^ p ^ r)) : ℤ) ≤ (p : ℤ) ^ r := by exact_mod_cast ho
    rw [w795580]
    exact min_le_min le_rfl (by linarith)
  linarith [Finset.sum_le_sum w220495]

end Frobenius

end w883580.v589840

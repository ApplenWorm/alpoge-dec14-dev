module
public import P.M62159
public import P.M47483
public import P.M88747
import P.M77897
import P.M88122
import P.M00188
import P.M11322
public import P.M50171
public import P.M52114

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466
section Exact
variable {L : Type*} [w694147 L]
private theorem w286683 {z : w560912 L} {R : ℝ} : w032032 z R ↔ z.v804745 R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
private theorem w377357 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
private theorem w748208 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.w439130.w181769.w067572 (c : ℕ)
    (w297025 : 4 * c + 1 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ {L : Type} [w694147 L] (x : w560912 L) (a : ℝ≥0), w523772 x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(w439130.w181769.v594492 s) * w225675 x ≤ a → dist x (x.v311397 a) ≤ s.w109547 c := by
  filter_upwards [w439130.w181769.w659038,
    w439130.w181769.w580555,
    w439130.w181769.w687751 1 (4 * c) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w705811] with s w946225 ⟨ht, hl, w513829⟩ w380577 ⟨_, _, w109547, _⟩ L _ x a hx ha hσ
  clear w297025
  have w308160 : 0 < s.lam := by linarith
  have w632629 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(w439130.w181769.v594492 s) := by positivity
    have zero : x = 0 := w196176.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (w603083 x))
    have range : w032032 x (0 : ℝ≥0) := zero ▸ ⟨w560912.w747297 (by simp), fun _ => w560912.w185575⟩
    rw [range.w630759, dist_self]
    exact (w109547 c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (w109547 c).le two_ne_zero).1 ?_
  calc dist x (x.v311397 a) ^ 2 ≤ a ^ 2 * (2 * ⌈(w439130.w181769.v594492 s)⌉₊ * w225675 x ^ 2 / a ^ 2) ^ ⌈(w439130.w181769.v594492 s)⌉₊ :=
        hx.w386026 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(w439130.w181769.v594492 s)) := by
        gcongr
        exact w748208 ht pos (w603083 x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ w632629 ((Real.log_le_iff_le_exp w632629).1 w946225)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using w380577
    _ = s.w109547 c ^ 2 := by rw [Sc.w109547, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : w058570 K}
end Model
end w357961.w080701

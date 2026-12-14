module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import P.M39926

@[expose] public section

noncomputable section
open scoped BigOperators

namespace w920300.v349236.v601317

def w686796 (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, f k

def v754757 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, μ i * ((w686796 f (i + 1) - max j (w686796 f i) : ℕ) : ℝ)

def w054825 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i : ℕ) : ℝ :=
  v754757 h f μ (w686796 f (i + 1)) + (w686796 f (i + 1) : ℝ) * μ i

def v466447 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max 0 (w054825 h f μ i - (j : ℝ) * μ i)

variable {h : ℕ} {f : ℕ → ℕ} {μ : ℕ → ℝ}

theorem w235258 (i : ℕ) : w686796 f (i + 1) = w686796 f i + f i := Finset.sum_range_succ _ _

theorem w514811 : Monotone (w686796 f) :=
  monotone_nat_of_le_succ fun n => by rw [w235258]; omega

theorem w430738 {n k : ℕ} (hk : k < w686796 f n) : ∃ i < n, w686796 f i ≤ k ∧ k < w686796 f (i + 1) := by
  induction n with
  | zero => simp [w686796] at hk
  | succ n ih =>
    by_cases hk' : k < w686796 f n
    · obtain ⟨i, hi, h1, h2⟩ := ih hk'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hk⟩

private theorem w932176 (a b j : ℕ) :
    b - max j a = b - max (j + 1) a + (if a ≤ j ∧ j < b then 1 else 0) := by
  simp only [Nat.max_def]
  split_ifs <;> omega

private theorem w080573 (j : ℕ) :
    v754757 h f μ j - v754757 h f μ (j + 1) =
      ∑ k ∈ Finset.range h, μ k * (if w686796 f k ≤ j ∧ j < w686796 f (k + 1) then 1 else 0) := by
  unfold v754757
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w932176 (w686796 f k) (w686796 f (k + 1)) j]
  push_cast; ring

theorem w409773 {i j : ℕ} (hi : i < h) (hj : w686796 f i ≤ j) (hj' : j < w686796 f (i + 1)) :
    v754757 h f μ j - v754757 h f μ (j + 1) = μ i := by
  rw [w080573, Finset.sum_eq_single i]
  · rw [if_pos ⟨hj, hj'⟩, mul_one]
  · intro k _ hki
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have := w514811 (f := f) (show k + 1 ≤ i by omega); omega
    · have := w514811 (f := f) (show i + 1 ≤ k by omega); omega
  · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'

theorem w381923 {j : ℕ} (hj : w686796 f h ≤ j) : v754757 h f μ j = 0 := by
  unfold v754757
  refine Finset.sum_eq_zero fun i hi => ?_
  have := w514811 (f := f) (show i + 1 ≤ h from Finset.mem_range.1 hi)
  rw [Nat.sub_eq_zero_of_le (le_trans (le_trans this hj) (le_max_left _ _)), Nat.cast_zero, mul_zero]

theorem w947725 : v754757 h f μ 0 = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := by
  unfold v754757
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_right (Nat.zero_le _), w235258, Nat.add_sub_cancel_left]
  ring

theorem w218546 (hμ : ∀ i < h, 0 ≤ μ i) (j : ℕ) : 0 ≤ v754757 h f μ j := Finset.sum_nonneg fun i hi => mul_nonneg (hμ i (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)

theorem w662067 (hμ : ∀ i < h, 0 ≤ μ i) : Antitone (v754757 h f μ) := by
  intro a b hab
  unfold v754757
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i (Finset.mem_range.1 hi))
  exact_mod_cast Nat.sub_le_sub_left (max_le_max hab le_rfl) _

theorem w475050 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {j k : ℕ} (hjk : j ≤ k) :
    v754757 h f μ k - v754757 h f μ (k + 1) ≤ v754757 h f μ j - v754757 h f μ (j + 1) := by
  by_cases hk : w686796 f h ≤ k
  · rw [w381923 hk, w381923 (show w686796 f h ≤ k + 1 by omega), sub_zero]
    exact sub_nonneg.2 (w662067 hμ (Nat.le_succ j))
  · push_neg at hk
    obtain ⟨b, hb, hb1, hb2⟩ := w430738 hk
    obtain ⟨a, ha, w350689, w158765⟩ := w430738 (lt_of_le_of_lt hjk hk)
    rw [w409773 hb hb1 hb2, w409773 ha w350689 w158765]
    apply hanti a b _ hb
    by_contra hc
    have := w514811 (f := f) (show b + 1 ≤ a by omega)
    omega

theorem w421042 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i) (j : ℕ) :
    v754757 h f μ j ≤ (w686796 f h : ℝ) * μ 0 := by
  calc v754757 h f μ j ≤ v754757 h f μ 0 := w662067 hμ (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := w947725
    _ ≤ ∑ i ∈ Finset.range h, (f i : ℝ) * μ 0 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hanti 0 i (Nat.zero_le i) (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)
    _ = (w686796 f h : ℝ) * μ 0 := by unfold w686796; rw [Nat.cast_sum, Finset.sum_mul]

theorem w945054 {i j : ℕ} (hi : i < h) (hj : w686796 f i ≤ j) (hj' : j ≤ w686796 f (i + 1)) :
    v754757 h f μ j = w054825 h f μ i - (j : ℝ) * μ i := by
  have key : ∀ d j, j + d = w686796 f (i + 1) → w686796 f i ≤ j →
      v754757 h f μ j = v754757 h f μ (w686796 f (i + 1)) + (d : ℝ) * μ i := by
    intro d; induction d with
    | zero => intro j hj _; rw [← hj]; simp
    | succ d ih =>
      intro j hj hj0
      have hs := w409773 (μ := μ) hi hj0 (show j < w686796 f (i + 1) by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 : v754757 h f μ j = v754757 h f μ (j + 1) + μ i := by linarith
      rw [h2, h1]
      push_cast
      ring
  rw [key (w686796 f (i + 1) - j) j (by omega) hj]
  unfold w054825; rw [Nat.cast_sub hj']; ring

private theorem w932819 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : w686796 f (i + 1) ≤ j) :
    v754757 h f μ j - v754757 h f μ (j + 1) ≤ μ i := by
  by_cases w937123 : w686796 f h ≤ j
  · rw [w381923 w937123, w381923 (show w686796 f h ≤ j + 1 by omega), sub_zero]
    exact hμ i hi
  · push_neg at w937123
    obtain ⟨k, hk, h1, h2⟩ := w430738 w937123
    rw [w409773 hk h1 h2]
    apply hanti i k _ hk
    by_contra hc
    have := w514811 (f := f) (show k + 1 ≤ i + 1 by omega)
    omega

private theorem w481427 (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : j < w686796 f i) :
    μ i ≤ v754757 h f μ j - v754757 h f μ (j + 1) := by
  obtain ⟨k, hk, h1, h2⟩ := w430738 (lt_of_lt_of_le hj (w514811 (f := f) hi.le))
  rw [w409773 hk h1 h2]
  apply hanti k i _ hi
  by_contra hc
  have := w514811 (f := f) (show i ≤ k by omega)
  omega

theorem w305822 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : w054825 h f μ i - (j : ℝ) * μ i ≤ v754757 h f μ j := by
  have w974735 : ∀ d, w054825 h f μ i - ((w686796 f (i + 1) + d : ℕ) : ℝ) * μ i ≤
      v754757 h f μ (w686796 f (i + 1) + d) := by
    intro d; induction d with
    | zero =>
      simp only [add_zero]; exact (w945054 hi (w514811 (Nat.le_succ i)) le_rfl).ge
    | succ d ih =>
      have hs := w932819 hμ hanti hi (show w686796 f (i + 1) ≤ w686796 f (i + 1) + d by omega)
      rw [← add_assoc]
      push_cast at ih hs ⊢
      linarith
  have w127870 : ∀ d, d ≤ w686796 f i → w054825 h f μ i - ((w686796 f i - d : ℕ) : ℝ) * μ i ≤
      v754757 h f μ (w686796 f i - d) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]; exact (w945054 hi le_rfl (w514811 (Nat.le_succ i))).ge
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hs := w481427 hanti hi (show w686796 f i - (d + 1) < w686796 f i by omega)
      rw [show w686796 f i - (d + 1) + 1 = w686796 f i - d by omega] at hs
      rw [Nat.cast_sub (by omega : d ≤ w686796 f i)] at ih'
      rw [Nat.cast_sub hd]
      push_cast at ih' ⊢
      linarith
  rcases le_total j (w686796 f i) with hj | hj
  · have := w127870 (w686796 f i - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at this
  · by_cases hj2 : j ≤ w686796 f (i + 1)
    · exact (w945054 hi hj hj2).ge
    · have := w974735 (j - w686796 f (i + 1))
      rwa [show w686796 f (i + 1) + (j - w686796 f (i + 1)) = j by omega] at this

theorem w529233 (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : v466447 h f μ i j ≤ v754757 h f μ j := by
  unfold v466447
  exact max_le (w218546 hμ j) (w305822 hμ hanti hi j)

theorem w675009 (i j : ℕ) : 0 ≤ v466447 h f μ i j := by unfold v466447; exact le_max_left _ _

theorem w511293 (hμ : ∀ i < h, 0 ≤ μ i) {i j : ℕ} (hi : i < h) (hj : j < f i) :
    v466447 h f μ i j = w054825 h f μ i - (j : ℝ) * μ i := by
  unfold v466447
  apply max_eq_right
  have h1 : (j : ℝ) ≤ w686796 f (i + 1) := by exact_mod_cast (show j ≤ w686796 f (i + 1) by rw [w235258]; omega)
  have h2 := mul_le_mul_of_nonneg_right h1 (hμ i hi)
  have h3 := w218546 (f := f) hμ (w686796 f (i + 1))
  unfold w054825
  linarith

theorem w179640 {i : ℕ} (w494011 : 0 ≤ μ i) : Antitone (v466447 h f μ i) := by
  intro a b hab
  unfold v466447
  apply max_le_max le_rfl
  have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h2 := mul_le_mul_of_nonneg_right h1 w494011
  linarith

theorem w293490 {i : ℕ} (w494011 : 0 ≤ μ i) (j : ℕ) :
    0 ≤ v466447 h f μ i j - v466447 h f μ i (j + 1) ∧
      v466447 h f μ i j - v466447 h f μ i (j + 1) ≤ μ i := by
  have e : v466447 h f μ i (j + 1) = max 0 ((w054825 h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold v466447; congr 1; push_cast; ring
  rw [e]
  unfold v466447
  exact w920300.v349236.w961191.w215911 w494011

theorem w988388 {i : ℕ} (w494011 : 0 ≤ μ i) (j : ℕ) :
    v466447 h f μ i j - v466447 h f μ i (j + 1) = μ i ∨ v466447 h f μ i (j + 1) = 0 := by
  have e : v466447 h f μ i (j + 1) = max 0 ((w054825 h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold v466447; congr 1; push_cast; ring
  rw [e]
  unfold v466447
  exact w920300.v349236.w961191.w105248 w494011

theorem w409793 (hμ : ∀ i < h, 0 ≤ μ i) {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.range (f i), v466447 h f μ i j =
      (f i : ℝ) * w054825 h f μ i - μ i * ((f i).choose 2 : ℝ) := by
  have e : ∀ j ∈ Finset.range (f i), v466447 h f μ i j = w054825 h f μ i - (j : ℝ) * μ i :=
    fun j hj => w511293 hμ hi (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl e,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    w920300.v349236.w961191.w777085]
  ring

theorem w019207 {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.Ico (w686796 f i) (w686796 f (i + 1)), v754757 h f μ j =
      (f i : ℝ) * v754757 h f μ (w686796 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ) := by
  have hc := w235258 (f := f) i
  rw [Finset.sum_Ico_eq_sum_range, show w686796 f (i + 1) - w686796 f i = f i by omega]
  have e : ∀ k ∈ Finset.range (f i), v754757 h f μ (w686796 f i + k) =
      v754757 h f μ (w686796 f (i + 1)) + ((f i : ℝ) * μ i - (k : ℝ) * μ i) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [w945054 (j := w686796 f i + k) hi (by omega) (by omega)]
    unfold w054825
    rw [hc]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul, w920300.v349236.w961191.w777085,
    Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

theorem v723173 :
    ∑ j ∈ Finset.range (w686796 f h), v754757 h f μ j =
      ∑ i ∈ Finset.range h,
        ((f i : ℝ) * v754757 h f μ (w686796 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
  have key : ∀ n ≤ h, ∑ j ∈ Finset.range (w686796 f n), v754757 h f μ j =
      ∑ i ∈ Finset.range n,
        ((f i : ℝ) * v754757 h f μ (w686796 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
    intro n; induction n with
    | zero => intro _; simp [w686796]
    | succ n ih =>
      intro hn
      rw [← Finset.sum_range_add_sum_Ico _ (w514811 (f := f) (Nat.le_succ n)), ih (by omega),
        w019207 (i := n) (by omega), Finset.sum_range_succ]
  exact key h le_rfl

theorem w824107 (hμ : ∀ i < h, 0 ≤ μ i) :
    ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range (f i), v466447 h f μ i j -
        ∑ j ∈ Finset.range (w686796 f h), v754757 h f μ j =
      ∑ i ∈ Finset.range h, (f i : ℝ) * μ i * (w686796 f i : ℝ) := by
  rw [v723173, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [w409793 hμ (Finset.mem_range.1 hi)]
  unfold w054825
  rw [w235258, Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

open scoped Classical in
def drop (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if Int.fract (w054825 h f μ i / μ i) * μ i < t then Int.fract (w054825 h f μ i / μ i) * μ i else 0

def w066827 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i j : ℕ) : ℝ :=
  max 0 (w054825 h f μ i - (j : ℝ) * μ i - drop h f μ t i)

private theorem w595693 {t : ℝ} {i : ℕ} (w494011 : 0 ≤ μ i) : 0 ≤ drop h f μ t i := by
  unfold drop
  split_ifs
  · exact mul_nonneg (Int.fract_nonneg _) w494011
  · exact le_rfl

private theorem w878000 {t : ℝ} (ht : 0 < t) (i : ℕ) : drop h f μ t i < t := by
  unfold drop
  split_ifs with hc
  · exact hc
  · exact ht

theorem w940962 {t : ℝ} {i : ℕ} (w494011 : 0 ≤ μ i) (j : ℕ) :
    w066827 h f μ t i j ≤ v466447 h f μ i j := by
  unfold w066827 v466447
  have := w595693 (h := h) (f := f) (t := t) w494011
  exact max_le_max le_rfl (by linarith)

theorem w974648 {t : ℝ} (ht : 0 < t) {i : ℕ} (w494011 : 0 ≤ μ i) (j : ℕ) :
    v466447 h f μ i j - t < w066827 h f μ t i j := by
  unfold w066827 v466447
  have hd := w878000 (h := h) (f := f) (μ := μ) ht i
  rcases le_total 0 (w054825 h f μ i - (j : ℝ) * μ i) with hx | hx
  · rw [max_eq_right hx]
    have := le_max_right 0 (w054825 h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith
  · rw [max_eq_left hx]
    have := le_max_left 0 (w054825 h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith

theorem w485513 (hμ : ∀ i < h, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i < h)
    (htμ : t ≤ μ i) (j : ℕ) :
    w066827 h f μ t i j - w066827 h f μ t i (j + 1) = 0 ∨
      (t ≤ w066827 h f μ t i j - w066827 h f μ t i (j + 1) ∧
        w066827 h f μ t i j - w066827 h f μ t i (j + 1) ≤ μ i) := by
  have w239942 : w066827 h f μ t i (j + 1) =
      max 0 (w054825 h f μ i - (j : ℝ) * μ i - drop h f μ t i - μ i) := by
    unfold w066827; congr 1; push_cast; ring
  rw [w239942]
  exact w920300.v349236.w961191.w365619 ht htμ j _ rfl

theorem w781846 {t : ℝ} (ht : 0 < t) {i : ℕ} (w494011 : 0 ≤ μ i) :
    ∑ j ∈ Finset.range (f i), v466447 h f μ i j - (f i : ℝ) * t ≤
      ∑ j ∈ Finset.range (f i), w066827 h f μ t i j := by
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (f i)) =>
    (w974648 (h := h) (f := f) (μ := μ) ht w494011 j).le
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this

end w920300.v349236.v601317


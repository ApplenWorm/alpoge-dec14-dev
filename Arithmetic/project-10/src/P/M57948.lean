module

public import P.M77897

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w904492.w656444
open w903466 w560912
variable {L : Type*} [w694147 L] {z z' : w560912 L}

def w833015 (z : w560912 L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

theorem w833015.w694196 (h : w833015 z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    v804745 z R where
  low a ha := top_unique (low.ge.trans (z.anti ha))
  high a ha := by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans high.le)

theorem w833015.w070293 (h : w833015 z) (h' : w833015 z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a : ℝ) (inf_le_inf_left _ ?_))
  · have : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉ := by
      have := Int.ceil_add_le (c - a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h' (c - a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h' (c - a), Int.ceil_sub_intCast]

theorem w833015.w823686 (h : w833015 z) (h' : w833015 z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  rw [w560912.w823686]
  simp only [h.w070293 h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ) - 1 < c by linarith [Int.ceil_lt_add_one c])
    have w118672 : ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [w118672])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)

theorem w833015.box (h : w833015 z) (h' : w833015 z') : w833015 (z ⊞₂ z') := fun c => by
  rw [h.w823686 h', h.w823686 h', Int.ceil_intCast]

theorem w953733 {R R' : ℝ} (h : v804745 z R) (h' : v804745 z' R') : v804745 (z ⊞₂ z') (R + R') where
  low c hc := by
    have := w570824 z z' (-R) (c + R)
    rwa [h.low _ le_rfl, h'.low _ (by linarith), inf_idem, top_le_iff, show -R + (c + R) = c by ring] at this
  high c hc := by
    obtain ⟨c', low, high⟩ := exists_between hc
    rw [w560912.w823686]
    refine bot_unique (iInf₂_le_of_le c' high (iSup_le fun a => ?_))
    rcases le_or_gt a R with ha | ha
    · rw [h'.high _ (by linarith), inf_bot_eq]
    · rw [h.high _ ha, bot_inf_eq]

private theorem w422413 (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k * n)

theorem w833015.v665726 : w833015 (0 : w560912 L) := fun a => by
  simp only [w767154, Int.cast_nonpos, Int.ceil_nonpos]

theorem w833015.smul (h : w833015 z) (n : ℕ) : w833015 ((n : ℝ≥0) • z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, w903466.v720974]
    exact w833015.v665726
  · intro a
    have ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [w927538 ne, w927538 ne, h, h (_ / _), NNReal.coe_natCast, w422413 a hn]

theorem w833015.v933416 (h : w833015 z) (q : ℤ) : w833015 (z.v933416 q) := fun a => by
  rw [w328518, w328518, h, Int.ceil_sub_intCast, Int.cast_sub]

private theorem w070920 {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : (m - (n + 1 : ℕ) : ℝ) ≤ m - n := by push_cast; linarith
    have cell : EqOn g (fun _ => g (m - n)) (Ioc (m - (n + 1 : ℕ) : ℝ) (m - n)) := fun a ha => by
      have : ⌈a⌉ = m - n := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      rw [hg a, this, Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m - n)) (int _ _),
      add_comm, intervalIntegral.integral_of_le le, setIntegral_congr_fun measurableSet_Ioc cell,
      ← intervalIntegral.integral_of_le le]
    simp

theorem w833015.w791695 (h : w833015 z) {R : ℕ} (hR : v804745 z R) (y : w560912 L) :
    w530770 z y = -R * y.v463997 + ∑ i ∈ Finset.range (2 * R), w530770 (v777704 (z.step (R - i))) y := by
  have := w070920 (g := fun a => w530770 (v777704 (z.step a)) y) (fun a => by rw [← h a])
    (w864124 z y) R (2 * R)
  rw [w727992 R.cast_nonneg (hR.low _ le_rfl) hR.high, ← Int.cast_natCast R, ← this]
  congr 2
  push_cast
  ring

theorem w833015.w649972 (h : w833015 z) {R : ℕ} (hR : v804745 z R) (S : L) :
    w530770 (v777704 S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  simp only [w044525 (v777704 S), h.w791695 hR, w489059, w229852, inf_comm S]
  ring

theorem w833015.w499633 (h : w833015 z) {R : ℕ} (hR : v804745 z R) :
    z.v463997 + R * v296260 L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa only [w259590, top_inf_eq, v296260] using h.w649972 hR ⊤

private theorem w346180 (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row : ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift : ∑ i ∈ Finset.range n, (2 * ((n + 1 : ℕ) - i : ℝ) - 1) * f i =
        ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i + 2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring

theorem w833015.w803044 (h : w833015 z) {R : ℕ} (hR : v804745 z R) :
    w225675 z ^ 2 = R ^ 2 * v296260 L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have meet : ∀ i k : ℕ, z.step (R - i) ⊓ z.step (R - k) = z.step (R - (min i k : ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have w721853 : ∀ i : ℕ, w530770 (v777704 (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - (min i k : ℕ))) - R * val (z.step (R - i)) := fun i => by
    simp only [← meet, ← h.w649972 hR, add_sub_cancel_right]
  have split : ∑ i ∈ Finset.range (2 * R), (2 * ((2 * R : ℕ) - i : ℝ) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← w206583, h.w791695 hR]
  simp only [w721853, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [w346180 fun i => val (z.step (R - i)), split, ← h.w499633 hR]
  ring

end w357961.w904492.w656444

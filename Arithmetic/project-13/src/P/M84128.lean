module

public import P.M31496
import P.M79233
import P.M96664

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803.w875043
open w903466 w560912
variable {L : Type*} [w694147 L] {a : ℝ} {k : ℝ≥0} {y u v : w560912 L}

def w649872 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def w761592 (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem w133317 (t : ℝ) : 0 ≤ w649872 a k t ∧ w649872 a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem w154230 : w761592 a k + w649872 a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, w761592, w649872, id, min_def, max_def]
  split_ifs <;> linarith

theorem w434915 : w143928 id := ⟨monotone_id, 1, fun t => by simp⟩

theorem w188482 (a : ℝ) (k : ℝ≥0) : w143928 (w649872 a k) := by
  refine ⟨fun s t h => by unfold w649872; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (w133317 t).1]
  exact (w133317 t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

theorem w493508 (a : ℝ) (k : ℝ≥0) : w143928 (w761592 a k) := by
  refine ⟨fun s t h => by unfold w761592; gcongr, 1 + k, fun t => ?_⟩
  have sum : w761592 a k t + w649872 a k t = t := congrFun w154230 t
  obtain ⟨h₀, h₁⟩ := w133317 (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem w926925 (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (w761592 a k) := by
  have w994276 := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at w994276

def mid (a : ℝ) (k : ℝ≥0) (y : w560912 L) : w560912 L := comp (w649872 a k) (w188482 a k) y

def w433116 (a : ℝ) (k : ℝ≥0) (y : w560912 L) : w560912 L := comp (w761592 a k) (w493508 a k) y

theorem w893494 (a : ℝ) (k : ℝ≥0) (y : w560912 L) : w433116 a k y ⊞₂ mid a k y = y := by
  rw [w433116, mid, w595814 _ _ _ _ (w154230 ▸ w434915)]
  simpa only [w154230] using v637671 w434915 y

theorem w767434 (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact w927665.w378893 _ _ fun b => h₀.trans (w133317 b).1
  · refine w927665.w120236 _ _ fun b => ?_
    simp only [w649872, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact w927665.w165091 _ _ fun b => (w133317 b).2.trans_lt (not_le.1 h₁)

theorem w155623 (c : ℝ) : (w433116 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine w927665.w120236 _ _ fun b => ?_
    simp only [w761592, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine w927665.w120236 _ _ fun b => ?_
    simp only [w761592, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem w717143 (T : L) (c : ℝ) : (k • v777704 T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [w903466.v720974, w767154]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [w927538 hk, w340612, div_le_iff₀ pos, zero_mul, one_mul]

theorem w213376 : (mid a k y).v804745 k where
  low c hc := by rw [w767434, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [w767434, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem w157092 {r : ℝ} (h : y.v804745 r) : (w433116 a k y).v804745 (r + k) where
  low c hc := by
    rw [w155623]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [w155623]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem w168240 {r c s : ℝ} (h : y.v804745 r) (hc : |c| ≤ s) : (y.v933416 c).v804745 (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

theorem w605761 (u v : w560912 L) : dist (w433116 a k u) (w433116 a k v) ≤ dist u v := by
  simpa only [w433116, NNReal.coe_one, one_mul] using
    (w996392 (w493508 a k) (w926925 a k)).dist_le_mul u v

theorem w189135 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • v777704 (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have w499190 : w143928 fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have w126701 : k • v777704 (y.step j) = comp _ w499190 y := by
    ext c
    rw [w717143]
    split_ifs with c₀ c₁
    · exact (w927665.w378893 _ _ fun b => by split_ifs <;> linarith).symm
    · exact (w927665.w120236 _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (w927665.w165091 _ _ fun b => by split_ifs <;> linarith).symm
  rw [w126701, mid, w559687, ← w080701.w711531.w077344 y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := w133317 (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [w649872, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [w649872, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

def w488766 (y u : w560912 L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem w491463 : w488766 y (mid a k y) := fun c => by
  rw [w767434]
  split_ifs <;> simp

theorem w269342 : w488766 y (w433116 a k y) := fun c => by
  rw [w155623]
  split_ifs <;> simp

theorem w488766.v933416 (h : w488766 y u) (c : ℝ) : w488766 y (u.v933416 c) := fun _ => h _

theorem w488766.w957266 (h : w488766 y u) (h' : w488766 y v) : w496816 u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem w851739 {r : ℝ≥0} (h : v.v804745 r) (u : w560912 L) : dist u (u.v311397 r) ≤ 2 * dist u v := by
  have short := (w743507 r).dist_le_mul u v
  rw [h.w630759, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.v311397 r) v]

end w357961.w075803.w875043

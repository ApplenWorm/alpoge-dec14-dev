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
  simp only [Pi.add_apply, id, w761592, w649872, max_def, min_def]
  split_ifs <;> linarith [k.coe_nonneg]

theorem w434915 : w143928 id := ⟨monotone_id, 1, fun t => by simp⟩

theorem w188482 (a : ℝ) (k : ℝ≥0) : w143928 (w649872 a k) := by
  refine ⟨fun s t h => by unfold w649872; gcongr, k, fun t => ?_⟩
  have m := w133317 (a := a) (k := k) t
  rw [abs_of_nonneg m.1]
  nlinarith [mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem w493508 (a : ℝ) (k : ℝ≥0) : w143928 (w761592 a k) := by
  refine ⟨fun s t h => by unfold w761592; gcongr, 1 + k, fun t => ?_⟩
  have e := congrFun (w154230 (a := a) (k := k)) t
  have m := w133317 (a := a) (k := k) t
  simp only [Pi.add_apply, id] at e
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t, mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem w926925 (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (w761592 a k) := by
  rw [show w761592 a k = fun t => max (min t a) (t + -k) from rfl]
  simpa using (LipschitzWith.id.min_const a).max
    (IsometryEquiv.addRight (-(k : ℝ))).isometry.lipschitzWith

def mid (a : ℝ) (k : ℝ≥0) (y : w560912 L) : w560912 L := comp (w649872 a k) (w188482 a k) y

def w433116 (a : ℝ) (k : ℝ≥0) (y : w560912 L) : w560912 L := comp (w761592 a k) (w493508 a k) y

theorem w893494 (a : ℝ) (k : ℝ≥0) (y : w560912 L) : w433116 a k y ⊞₂ mid a k y = y := by
  rw [w541394, w433116, mid,
    w927665.w035470 _ _ _ _ (w154230 ▸ w434915)]
  simp only [w154230, w560912.v637671]

theorem w767434 (c : ℝ) :
    (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  unfold mid
  split_ifs with h₀ h₁
  · exact w927665.w378893 _ _ fun b => h₀.trans (w133317 b).1
  · refine w927665.w120236 _ _ fun b => ?_
    simp only [w649872, max_def, min_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · exact w927665.w165091 _ _ fun b => (w133317 b).2.trans_lt (not_le.1 h₁)

theorem w155623 (c : ℝ) : (w433116 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  unfold w433116
  have := k.coe_nonneg
  split_ifs <;> refine w927665.w120236 _ _ fun b => ?_ <;>
    simp only [w761592, max_def, min_def] <;> split_ifs <;> constructor <;> intro <;> linarith

theorem w717143 (T : L) (c : ℝ) :
    (k • v777704 T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [v050755, w994537, ite_eq_left rfl, w683294, NNReal.coe_zero]
    split_ifs <;> rfl
  · have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    rw [w927538 hk, w340612]
    simp only [div_le_iff₀ hk', zero_mul, one_mul]

theorem w213376 : (mid a k y).v804745 k where
  low c hc := by rw [w767434, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by
    rw [w767434, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right (not_le.2 hc)]

theorem w157092 {r : ℝ} (h : y.v804745 r) : (w433116 a k y).v804745 (r + k) where
  low c hc := by rw [w155623]; split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by rw [w155623]; split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem w168240 {r c s : ℝ} (h : y.v804745 r) (hc : |c| ≤ s) :
    (y.v933416 c).v804745 (r + s) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  exact ⟨fun b hb => by rw [w328518]; exact h.low _ (by linarith),
    fun b hb => by rw [w328518]; exact h.high _ (by linarith)⟩

theorem w605761 (u v : w560912 L) : dist (w433116 a k u) (w433116 a k v) ≤ dist u v := by
  simpa [w433116] using (w560912.w996392 (w493508 a k) (w926925 a k)).dist_le_mul u v

theorem w189135 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • v777704 (y.step j)) ^ 2 ≤
      k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  let ψ : ℝ → ℝ := fun t => if j ≤ t then k else 0
  have hψ : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ k := fun t => by simp only [ψ]; split_ifs <;> simp [hk]
  have w499190 : w143928 ψ := by
    refine ⟨fun s t h => by simp only [ψ]; split_ifs <;> linarith, k, fun t => ?_⟩
    rw [abs_of_nonneg (hψ t).1]
    nlinarith [hψ t, mul_nonneg hk (abs_nonneg t)]
  have e : k • v777704 (y.step j) = comp ψ w499190 y := by
    ext c
    rw [w717143]
    split_ifs with hc hc'
    · exact (w927665.w378893 _ _ fun b => hc.trans (hψ b).1).symm
    · refine (w927665.w120236 _ _ fun b => ?_).symm
      simp only [ψ]
      split_ifs <;> constructor <;> intro <;> linarith
    · exact (w927665.w165091 _ _ fun b => (hψ b).2.trans_lt (not_le.1 hc')).symm
  rw [e, mid, w560912.w559687, ← w080701.w711531.w077344 y (by linarith)]
  calc ∫ t, (w649872 a k t - ψ t) ^ 2 ∂y.v008408
      ≤ ∫ t, (Set.Ico a (a + k)).indicator (fun _ => (k : ℝ) ^ 2) t ∂y.v008408 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
          ((integrable_const _).indicator measurableSet_Ico) (ae_of_all _ fun t => ?_)
        simp only [w649872, ψ, Set.indicator_apply, Set.mem_Ico, max_def, min_def]
        by_cases hI : a ≤ t ∧ t < a + k
        · rw [ite_eq_left hI]; split_ifs <;> nlinarith
        · rw [ite_eq_right hI]; rcases not_and_or.1 hI with hI | hI <;> split_ifs <;> nlinarith
    _ = _ := by rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]

def w488766 (y u : w560912 L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem w491463 : w488766 y (mid a k y) := fun c => by
  rw [w767434]
  split_ifs <;> simp

theorem w269342 : w488766 y (w433116 a k y) := fun c => by
  rw [w155623]
  split_ifs <;> exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem w488766.v933416 (h : w488766 y u) (c : ℝ) : w488766 y (u.v933416 c) := fun d => by
  rw [w328518]
  exact h _

theorem w488766.w957266 (h : w488766 y u) (h' : w488766 y v) : w496816 u v := fun s t => by
  rcases h s with hs | hs | ⟨b, hb⟩
  · exact Or.inr (hs ▸ le_top)
  · exact Or.inl (hs ▸ bot_le)
  rcases h' t with ht | ht | ⟨b', hb'⟩
  · exact Or.inl (ht ▸ le_top)
  · exact Or.inr (ht ▸ bot_le)
  rw [← hb, ← hb']
  exact (le_total b' b).imp (fun hh => y.anti hh) (fun hh => y.anti hh)

theorem w851739 {r : ℝ≥0} (h : v.v804745 r) (u : w560912 L) : dist u (u.v311397 r) ≤ 2 * dist u v :=
  w813828 h

end w357961.w075803.w875043

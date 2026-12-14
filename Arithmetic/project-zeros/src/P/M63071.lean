module
public import P.M19124
public import P.M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {g : w566519} {i₀ kl w202795 m : ℕ}

private theorem w458670 {g : w566519} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.w158275 i) (h' : μ ∈ g.w158275 i') :
    i = i' := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.w158275 a → μ ∈ g.w158275 b → False := by
    intro a b hab ha hb
    simp only [w566519.w158275, Set.mem_Ioc] at ha hb
    have hab' : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.w890138.le
    have h1 := Real.exp_le_exp.mpr hab'
    have h2 := mul_le_mul_of_nonneg_left h1 g.w751549.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i i' with hlt | heq | hgt
  exacts [(key hlt h h').elim, heq, (key hgt h' h).elim]

private theorem w476228 {s : Finset ℕ} {h : ℕ → ℝ≥0} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.w158275 i')
    (hz : ∀ i, μ ∉ g.w158275 i → h i = 0) : ∑ i ∈ s, h i = if i' ∈ s then h i' else 0 := by
  split_ifs with hs
  · exact Finset.sum_eq_single_of_mem i' hs fun i _ hi => hz i fun hm => hi (w458670 hm hμ)
  · exact Finset.sum_eq_zero fun i hi => hz i fun hm => hs ((w458670 hm hμ) ▸ hi)

private theorem w107326 {k row j : ℕ} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.w158275 i') :
    w298231 g i₀ kl w202795 k row j μ =
      if i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795) ∧ ((i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)) then 1
      else 0 := by
  unfold w298231
  rw [w476228 hμ (fun i hi => by split_ifs <;> simp [hi])]
  by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795)
  · by_cases h2 : (i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Set.indicator_of_mem hμ]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

private theorem w831665 {k row j : ℕ} {μ : ℝ} (hμ : ∀ i, μ ∉ g.w158275 i) :
    w298231 g i₀ kl w202795 k row j μ = 0 := by
  unfold w298231
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hμ i]

private theorem w284028 (k row j : ℕ) (μ : ℝ) :
    w298231 g i₀ kl w202795 k row j μ = 0 ∨ w298231 g i₀ kl w202795 k row j μ = 1 := by
  by_cases hμ : ∃ i', μ ∈ g.w158275 i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [w107326 hi']
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  · push_neg at hμ
    exact Or.inl (w831665 hμ)

private theorem w204255 (k row j : ℕ) (μ : ℝ) : w298231 g i₀ kl w202795 k row j μ ≤ 1 := by
  rcases w284028 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) k row j μ with h | h <;> rw [h]
  exact zero_le_one

private theorem w445653 {k k' row j j' : ℕ} (hk : k ≤ k') (hj : j' ≤ j) (μ : ℝ) :
    w298231 g i₀ kl w202795 k row j μ ≤ w298231 g i₀ kl w202795 k' row j' μ := by
  by_cases hμ : ∃ i', μ ∈ g.w158275 i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [w107326 hi', w107326 hi']
    split_ifs with h1 h2
    exacts [le_rfl, (h2 ⟨h1.1, by omega⟩).elim, zero_le, le_rfl]
  · push_neg at hμ
    rw [w831665 hμ]
    exact zero_le

private theorem w350420 {k row j i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.w158275 i) (hμ' : μ' ∈ g.w158275 i) :
    w298231 g i₀ kl w202795 k row j μ = w298231 g i₀ kl w202795 k row j μ' := by
  rw [w107326 hμ, w107326 hμ']

private theorem w749183 (k row j : ℕ) : Measurable (w298231 g i₀ kl w202795 k row j) := by
  unfold w298231
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k)
  · simp only [if_pos hc]
    exact measurable_one.indicator measurableSet_Ioc
  · simp only [if_neg hc]
    exact measurable_const

private theorem w182931 (m k : ℕ) : w559094 m k < 1 := by
  unfold w559094
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
    rw [div_lt_one (by positivity)]
    have : m - k < 5 * m := by omega
    exact_mod_cast this

private theorem w490244 (m k : ℕ) : w559094 m k + (1 - w559094 m k) = 1 :=
  add_tsub_cancel_of_le (w182931 m k).le

private theorem w573829 {m k k' : ℕ} (hk : k ≤ k') : w559094 m k' ≤ w559094 m k := by
  unfold w559094
  gcongr

private theorem w074399 (d row j : ℕ) (μ : ℝ) : w958551 g i₀ kl w202795 m (d + 1) row j μ =
    if row ≤ m - (d + 1) ∧ w958551 g i₀ kl w202795 m d row j μ = 1 then
      w559094 m (m - (d + 1)) + (1 - w559094 m (m - (d + 1))) * w298231 g i₀ kl w202795 (m - (d + 1)) row j μ
    else w958551 g i₀ kl w202795 m d row j μ := rfl

private theorem w646196 (d row j : ℕ) (μ : ℝ) :
    w958551 g i₀ kl w202795 m d row j μ ≤ w298231 g i₀ kl w202795 m row j μ := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [w074399]
    split_ifs with h
    · calc _ ≤ w559094 m (m - (d + 1)) + (1 - w559094 m (m - (d + 1))) * 1 := by
            gcongr; exact w204255 _ _ _ _
        _ = 1 := by rw [mul_one]; exact w490244 _ _
        _ = w958551 g i₀ kl w202795 m d row j μ := h.2.symm
        _ ≤ _ := ih
    · exact ih

private theorem w850035 (d row j : ℕ) (μ : ℝ) : w958551 g i₀ kl w202795 m d row j μ ≤ 1 :=
  (w646196 d row j μ).trans (w204255 _ _ _ _)

private theorem w688918 (d row j : ℕ) (μ : ℝ) :
    w958551 g i₀ kl w202795 m d row j μ = 1 ∨ w958551 g i₀ kl w202795 m d row j μ ≤ w559094 m (m - d) := by
  induction d with
  | zero =>
    show w298231 g i₀ kl w202795 m row j μ = 1 ∨ w298231 g i₀ kl w202795 m row j μ ≤ w559094 m (m - 0)
    rcases w284028 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) m row j μ with h | h
    · right; rw [h]; exact zero_le
    · left; exact h
  | succ d ih =>
    rw [w074399]
    split_ifs with h
    · rcases w284028 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) (m - (d + 1)) row j μ with hs | hs
      · right; rw [hs, mul_zero, add_zero]
      · left; rw [hs, mul_one]; exact w490244 _ _
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h'.trans (w573829 (by omega)))

private theorem w729067 (d row j : ℕ) (μ : ℝ) {k' : ℕ} (hk' : k' ≤ m - d)
    (h : w298231 g i₀ kl w202795 k' row j μ = 1) : w958551 g i₀ kl w202795 m d row j μ = 1 := by
  induction d with
  | zero =>
    show w298231 g i₀ kl w202795 m row j μ = 1
    exact le_antisymm (w204255 _ _ _ _) (h ▸ w445653 (by omega) le_rfl μ)
  | succ d ih =>
    have ht := ih (by omega)
    rw [w074399]
    split_ifs with hc
    · have hs : w298231 g i₀ kl w202795 (m - (d + 1)) row j μ = 1 :=
        le_antisymm (w204255 _ _ _ _) (h ▸ w445653 hk' le_rfl μ)
      rw [hs, mul_one]; exact w490244 _ _
    · exact ht

private theorem w439452 (d row j : ℕ) (μ : ℝ) :
    w958551 g i₀ kl w202795 m d row (j + 1) μ ≤ w958551 g i₀ kl w202795 m d row j μ := by
  induction d with
  | zero => exact w445653 le_rfl (Nat.le_succ j) μ
  | succ d ih =>
    rw [w074399, w074399]
    by_cases hr : row ≤ m - (d + 1)
    · by_cases h1 : w958551 g i₀ kl w202795 m d row j μ = 1
      · by_cases h2 : w958551 g i₀ kl w202795 m d row (j + 1) μ = 1
        · rw [if_pos ⟨hr, h2⟩, if_pos ⟨hr, h1⟩]
          gcongr
          exact w445653 le_rfl (Nat.le_succ j) μ
        · rw [if_neg (fun h => h2 h.2), if_pos ⟨hr, h1⟩]
          rcases w688918 d row (j + 1) μ with h | h
          · exact (h2 h).elim
          · exact h.trans ((w573829 (by omega)).trans le_self_add)
      · have h2 : ¬ w958551 g i₀ kl w202795 m d row (j + 1) μ = 1 := fun h2 =>
          h1 (le_antisymm (w850035 _ _ _ _) (calc (1 : ℝ≥0) = _ := h2.symm
            _ ≤ _ := ih))
        rw [if_neg (fun h => h2 h.2), if_neg (fun h => h1 h.2)]
        exact ih
    · rw [if_neg (fun h => hr h.1), if_neg (fun h => hr h.1)]
      exact ih

private theorem w705599 (d row j : ℕ) : Measurable (w958551 g i₀ kl w202795 m d row j) := by
  induction d with
  | zero => exact w749183 _ _ _
  | succ d ih =>
    have hs : MeasurableSet {μ | row ≤ m - (d + 1) ∧ w958551 g i₀ kl w202795 m d row j μ = 1} := by
      by_cases hr : row ≤ m - (d + 1)
      · simp only [hr, true_and]
        exact ih (measurableSet_singleton 1)
      · simp only [hr, false_and, Set.ofPred_false]
        exact MeasurableSet.empty
    have he : w958551 g i₀ kl w202795 m (d + 1) row j = fun μ =>
        if row ≤ m - (d + 1) ∧ w958551 g i₀ kl w202795 m d row j μ = 1 then
          w559094 m (m - (d + 1)) + (1 - w559094 m (m - (d + 1))) * w298231 g i₀ kl w202795 (m - (d + 1)) row j μ
        else w958551 g i₀ kl w202795 m d row j μ := funext fun μ => w074399 d row j μ
    rw [he]
    exact Measurable.ite hs (measurable_const.add (measurable_const.mul (w749183 _ _ _))) ih

private theorem w731305 (d row j : ℕ) {i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.w158275 i)
    (hμ' : μ' ∈ g.w158275 i) : w958551 g i₀ kl w202795 m d row j μ = w958551 g i₀ kl w202795 m d row j μ' := by
  induction d with
  | zero => exact w350420 hμ hμ'
  | succ d ih => rw [w074399, w074399, ih, w350420 hμ hμ']

private theorem w266723 {k row j i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 i')
    (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795)) (hh : i₀ ≤ i') :
    w298231 g i₀ kl w202795 k row j μ = if row + j < k then 1 else 0 := by
  rw [w107326 hμ]
  by_cases h : row + j < k
  · rw [if_pos ⟨hb, Or.inl ⟨hh, h⟩⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩ <;> omega

private theorem w836695 {i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 i') (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795))
    (hh : i₀ ≤ i') (d row j : ℕ) :
    w958551 g i₀ kl w202795 m d row j μ =
      if m ≤ row + j then 0 else if m - d ≤ row + j then w559094 m (row + j) else 1 := by
  induction d with
  | zero =>
    show w298231 g i₀ kl w202795 m row j μ = _
    rw [w266723 hμ hb hh]
    split_ifs <;> first | rfl | omega
  | succ d ih =>
    rw [w074399, ih]
    by_cases h0 : m ≤ row + j
    · simp [h0]
    · by_cases h1 : m - d ≤ row + j
      · have hl : w559094 m (row + j) ≠ 1 := (w182931 _ _).ne
        have w860464 : m - (d + 1) ≤ row + j := by omega
        simp only [h0, h1, w860464, if_false, if_true, hl, and_false]
      · have w860464 : ¬ m - (d + 1) ≤ row + j ∨ m - (d + 1) = row + j := by omega
        have hr : row ≤ m - (d + 1) := by omega
        simp only [h0, h1, if_false, hr, true_and, if_true]
        rw [w266723 hμ hb hh]
        by_cases h2 : row + j < m - (d + 1)
        · rw [if_pos h2, mul_one, w490244, if_neg (by omega)]
        · have he : m - (d + 1) = row + j := by omega
          rw [if_neg h2, mul_zero, add_zero, if_pos (by omega), he]

theorem w036835 (hK : i₀ + w202795 ≤ g.K) {n k row : ℕ} (hk : k ≤ n) :
    w883580.w849085 n (w298231 g i₀ kl w202795 k row) ∧ g.w616240 (w298231 g i₀ kl w202795 k row) ∧
      ∀ j μ, w298231 g i₀ kl w202795 k row j μ = 0 ∨ w298231 g i₀ kl w202795 k row j μ = 1 := by
  refine ⟨⟨fun j => w749183 k row j, ⟨1, fun j μ => w204255 k row j μ⟩,
    fun j μ => w445653 le_rfl (Nat.le_succ j) μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => w350420 hμ hμ', fun j μ hμ => ?_⟩, fun j μ => w284028 k row j μ⟩
  · by_cases hμ : ∃ i', μ ∈ g.w158275 i'
    · obtain ⟨i', hi'⟩ := hμ
      rw [w107326 hi', if_neg]
      · rfl
      · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> omega
    · push_neg at hμ
      exact w831665 hμ
  · unfold w298231
    refine Finset.sum_eq_zero fun i hi => ?_
    have w838541 : i < g.K := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    split_ifs <;> simp [hμ i w838541]

theorem w002319 (hK : i₀ + w202795 ≤ g.K) {n : ℕ} (hmn : m ≤ n) (d row : ℕ) :
    w883580.w849085 n (w958551 g i₀ kl w202795 m d row) ∧ g.w616240 (w958551 g i₀ kl w202795 m d row) ∧
      ∀ j μ, w958551 g i₀ kl w202795 m d row j μ ≤ w298231 g i₀ kl w202795 m row j μ := by
  have hs := w036835 (kl := kl) (row := row) hK hmn
  refine ⟨⟨fun j => w705599 d row j, ⟨1, fun j μ => w850035 d row j μ⟩,
    fun j μ => w439452 d row j μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => w731305 d row j hμ hμ', fun j μ hμ => ?_⟩,
    fun j μ => w646196 d row j μ⟩
  · exact le_antisymm ((w646196 d row j μ).trans (le_of_eq (congrFun (hs.1.2.2.2 j hj) μ)))
      (zero_le)
  · exact le_antisymm ((w646196 d row j μ).trans (le_of_eq (hs.2.1.2 j μ hμ))) (zero_le)

theorem w606187 {k d row : ℕ} (w453312 : k + (d + 1) = m) (w908846 : row ≤ k) :
    w958551 g i₀ kl w202795 m d row = w570461 m k (w958551 g i₀ kl w202795 m d) row + (1 - w559094 m k) • w847949 (w958551 g i₀ kl w202795 m d) row ∧
    w958551 g i₀ kl w202795 m (d + 1) row =
      w570461 m k (w958551 g i₀ kl w202795 m d) row + (1 - w559094 m k) • w298231 g i₀ kl w202795 k row ∧
    (∀ j μ, w298231 g i₀ kl w202795 k row j μ ≤ w847949 (w958551 g i₀ kl w202795 m d) row j μ) ∧
    (∀ j μ, w570461 m k (w958551 g i₀ kl w202795 m d) row j μ ≤ w559094 m k) ∧
    (∀ j μ, w847949 (w958551 g i₀ kl w202795 m d) row j μ ≠ 0 → w570461 m k (w958551 g i₀ kl w202795 m d) row j μ = w559094 m k) := by
  have hk : m - (d + 1) = k := by omega
  have hS : ∀ j μ, w298231 g i₀ kl w202795 k row j μ = 1 → w958551 g i₀ kl w202795 m d row j μ = 1 :=
    fun j μ h => w729067 d row j μ (by omega) h
  have w513829 : ∀ j μ, w958551 g i₀ kl w202795 m d row j μ ≠ 1 → w958551 g i₀ kl w202795 m d row j μ ≤ w559094 m k :=
    fun j μ h => ((w688918 d row j μ).resolve_left h).trans (w573829 (by omega))
  refine ⟨funext fun j => funext fun μ => ?_, funext fun j => funext fun μ => ?_, fun j μ => ?_,
    fun j μ => ?_, fun j μ h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w570461, w847949]
    by_cases ht : w958551 g i₀ kl w202795 m d row j μ = 1
    · rw [if_pos ht, if_pos ht, mul_one, w490244]
      exact ht
    · rw [if_neg ht, if_neg ht, mul_zero, add_zero]
  · rw [w074399, hk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w570461]
    by_cases ht : w958551 g i₀ kl w202795 m d row j μ = 1
    · rw [if_pos ⟨w908846, ht⟩, if_pos ht]
    · rw [if_neg (fun h => ht h.2), if_neg ht]
      rcases w284028 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) k row j μ with hs | hs
      exacts [by rw [hs, mul_zero, add_zero], (ht (hS j μ hs)).elim]
  · unfold w847949
    rcases w284028 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) k row j μ with hs | hs
    · rw [hs]; exact zero_le
    · rw [hs, if_pos (hS j μ hs)]
  · unfold w570461
    split_ifs with ht
    exacts [le_rfl, w513829 j μ ht]
  · unfold w847949 at h
    unfold w570461
    split_ifs at h with ht
    · rw [if_pos ht]
    · exact absurd rfl h

theorem w595808 {k d row : ℕ} (w453312 : k + (d + 1) = m) (w908846 : k < row) :
    w958551 g i₀ kl w202795 m (d + 1) row = w958551 g i₀ kl w202795 m d row := by
  funext j μ
  rw [w074399, if_neg (fun h => absurd h.1 (by omega))]

theorem w248162 {κ : ℕ} (α : w536022 κ m) (j : ℕ) (μ : ℝ) :
    w958551 g i₀ kl w202795 m m α.2 j μ ≤ w715442 g i₀ kl w202795 α j μ := by
  by_cases hμ : ∃ i', μ ∈ g.w158275 i'
  · obtain ⟨i', hi'⟩ := hμ
    unfold w715442
    rw [w476228 hi' (fun i hi => by simp [hi])]
    by_cases hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795)
    · rw [if_pos hb, Set.indicator_of_mem hi', Pi.one_apply, mul_one]
      by_cases hh : i₀ ≤ i'
      · rw [if_pos hh, w836695 hi' hb hh]
        split_ifs with h1 h2
        · exact zero_le
        · unfold w559094
          rw [Nat.sub_sub]
        · omega
      · rw [if_neg hh]
        refine (w646196 _ _ _ _).trans ?_
        rw [w107326 hi']
        by_cases hj : j < m
        · rw [if_pos hj]
          split_ifs <;> simp
        · rw [if_neg hj, if_neg]
          rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> omega
    · rw [if_neg hb]
      refine (w646196 _ _ _ _).trans (le_of_eq ?_)
      rw [w107326 hi', if_neg (fun h => hb h.1)]
  · push_neg at hμ
    exact (w646196 _ _ _ _).trans (le_of_eq (w831665 hμ)) |>.trans (zero_le)

end w920300.v193216.w058697

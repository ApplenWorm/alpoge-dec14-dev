module
public import P.M74365

public section

namespace w387988.w304991

open MeasureTheory

private lemma w921829 {n : ℤ} (hn : 0 ≤ n) :
    (({B : ℤ | |B| ≤ n}.ncard : ℕ) : ℝ) = 2 * n + 1 := by
  have : {B : ℤ | |B| ≤ n} = ↑(Finset.Icc (-n) n) := by ext; simp [abs_le]
  rw [this, Set.ncard_coe_finset, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

private lemma w120850 {s : Set ℤ} {n : ℤ} {r : ℝ} (hs : s = {B | |B| ≤ n}) (hn : 0 ≤ n)
    (h₁ : (n : ℝ) ≤ r) (h₂ : r ≤ n + 1) : s.Finite ∧ |(s.ncard : ℝ) - 2 * r| ≤ 1 := by
  subst hs
  refine ⟨(Set.finite_Icc (-n) n).subset fun B hB => abs_le.mp hB, ?_⟩
  rw [w921829 hn, abs_le]
  constructor <;> linarith

private lemma w386132 (t : ℝ) :
    {B : ℤ | 27 * (B : ℝ) ^ 2 ≤ t}.Finite ∧
      |(({B : ℤ | 27 * (B : ℝ) ^ 2 ≤ t}.ncard : ℕ) : ℝ) - volume.real {b : ℝ | 27 * b ^ 2 ≤ t}| ≤
        1 ∧ volume {b : ℝ | 27 * b ^ 2 ≤ t} ≠ ⊤ := by
  rcases lt_or_ge t 0 with ht | ht
  · have hR : {b : ℝ | 27 * b ^ 2 ≤ t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun b (hb : _ ≤ _) => by nlinarith [sq_nonneg b]
    have w512847 : {B : ℤ | 27 * (B : ℝ) ^ 2 ≤ t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun B (hB : _ ≤ _) => by nlinarith [sq_nonneg (B : ℝ)]
    simp [hR, w512847]
  set r := √(t / 27)
  have key (b : ℝ) : 27 * b ^ 2 ≤ t ↔ |b| ≤ r := by
    rw [abs_le, ← Real.sq_le (by positivity), le_div_iff₀ (by norm_num), mul_comm]
  have hR : {b : ℝ | 27 * b ^ 2 ≤ t} = Set.Icc (-r) r := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, key, abs_le]
  have w512847 : {B : ℤ | 27 * (B : ℝ) ^ 2 ≤ t} = {B | |B| ≤ ⌊r⌋} := by
    ext B
    simp only [Set.mem_ofPred_eq, key, Int.le_floor, Int.cast_abs]
  have h0 : 0 ≤ r := Real.sqrt_nonneg _
  obtain ⟨hf, hc⟩ := w120850 w512847 (Int.floor_nonneg.mpr h0) (Int.floor_le r)
    (Int.lt_floor_add_one r).le
  refine ⟨hf, ?_, by rw [hR, Real.volume_Icc]; exact ENNReal.ofReal_ne_top⟩
  rwa [hR, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
    show r - -r = 2 * r by ring]

private lemma w235837 (t : ℝ) :
    {B : ℤ | 27 * (B : ℝ) ^ 2 < t}.Finite ∧
      |(({B : ℤ | 27 * (B : ℝ) ^ 2 < t}.ncard : ℕ) : ℝ) - volume.real {b : ℝ | 27 * b ^ 2 < t}| ≤
        1 ∧ volume {b : ℝ | 27 * b ^ 2 < t} ≠ ⊤ := by
  rcases le_or_gt t 0 with ht | ht
  · have hR : {b : ℝ | 27 * b ^ 2 < t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun b (hb : _ < _) => by nlinarith [sq_nonneg b]
    have w512847 : {B : ℤ | 27 * (B : ℝ) ^ 2 < t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun B (hB : _ < _) => by nlinarith [sq_nonneg (B : ℝ)]
    simp [hR, w512847]
  set r := √(t / 27)
  have key (b : ℝ) : 27 * b ^ 2 < t ↔ |b| < r := by
    rw [abs_lt, ← Real.sq_lt, lt_div_iff₀ (by norm_num), mul_comm]
  have hR : {b : ℝ | 27 * b ^ 2 < t} = Set.Ioo (-r) r := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, key, abs_lt]
  have w512847 : {B : ℤ | 27 * (B : ℝ) ^ 2 < t} = {B | |B| ≤ ⌈r⌉ - 1} := by
    ext B
    simp only [Set.mem_ofPred_eq, key, Int.le_sub_one_iff, Int.lt_ceil, Int.cast_abs]
  have h0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hn : 0 ≤ ⌈r⌉ - 1 := by have := Int.ceil_pos.mpr h0; omega
  obtain ⟨hf, hc⟩ := w120850 w512847 hn (by push_cast; linarith [Int.ceil_lt_add_one r])
    (by push_cast; linarith [Int.le_ceil r])
  refine ⟨hf, ?_, by rw [hR, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top⟩
  rwa [hR, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    show r - -r = 2 * r by ring]

private lemma w286808 {s t : Set ℤ} {u v : Set ℝ} (hst : s ⊆ t) (ht : t.Finite) (huv : u ⊆ v)
    (hu : MeasurableSet u) (w573381 : volume v ≠ ⊤) (h₁ : |(t.ncard : ℝ) - volume.real v| ≤ 1)
    (h₂ : |(s.ncard : ℝ) - volume.real u| ≤ 1) :
    (t \ s).Finite ∧ |((t \ s).ncard : ℝ) - volume.real (v \ u)| ≤ 2 := by
  refine ⟨ht.sdiff, ?_⟩
  have hc : ((t \ s).ncard : ℝ) = t.ncard - s.ncard := by
    rw [← Set.ncard_sdiff_add_ncard_of_subset hst ht]
    push_cast
    ring
  rw [hc, measureReal_sdiff huv hu w573381]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem w506068 : w073832 := by
  intro σ hσ X hX A
  unfold w304640
  rw [← measureReal_def]
  rcases hσ with rfl | rfl
  · have w512847 : {B : ℤ | 0 < 1 * w160820 A B ∧ ((1 * w160820 A B : ℤ) : ℝ) ≤ X} =
        {B : ℤ | 27 * (B : ℝ) ^ 2 ≤ X - 4 * A ^ 3} \ {B : ℤ | 27 * (B : ℝ) ^ 2 ≤ -4 * A ^ 3} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, w160820, not_le, ← Int.cast_pos (R := ℝ)]
      push_cast
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hR : {b : ℝ | ((A : ℝ), b) ∈ w844503 1 X} =
        {b : ℝ | 27 * b ^ 2 ≤ X - 4 * A ^ 3} \ {b : ℝ | 27 * b ^ 2 ≤ -4 * A ^ 3} := by
      ext b
      simp only [w844503, Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
      push_cast
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    obtain ⟨hf, hc₁, w573381⟩ := w386132 (X - 4 * A ^ 3)
    obtain ⟨-, hc₂, -⟩ := w386132 (-4 * A ^ 3)
    rw [w512847, hR]
    exact w286808 (fun B (hB : _ ≤ _) => show _ ≤ _ by linarith) hf
      (fun b (hb : _ ≤ _) => show _ ≤ _ by linarith)
      (measurableSet_le (by fun_prop) measurable_const) w573381 hc₁ hc₂
  · have w512847 : {B : ℤ | 0 < -1 * w160820 A B ∧ ((-1 * w160820 A B : ℤ) : ℝ) ≤ X} =
        {B : ℤ | 27 * (B : ℝ) ^ 2 < -4 * A ^ 3} \ {B : ℤ | 27 * (B : ℝ) ^ 2 < -X - 4 * A ^ 3} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, w160820, not_lt, ← Int.cast_pos (R := ℝ)]
      push_cast
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hR : {b : ℝ | ((A : ℝ), b) ∈ w844503 (-1) X} =
        {b : ℝ | 27 * b ^ 2 < -4 * A ^ 3} \ {b : ℝ | 27 * b ^ 2 < -X - 4 * A ^ 3} := by
      ext b
      simp only [w844503, Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
      push_cast
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    obtain ⟨hf, hc₁, w573381⟩ := w235837 (-4 * A ^ 3)
    obtain ⟨-, hc₂, -⟩ := w235837 (-X - 4 * A ^ 3)
    rw [w512847, hR]
    exact w286808 (fun B (hB : _ < _) => show _ < _ by linarith) hf
      (fun b (hb : _ < _) => show _ < _ by linarith)
      (measurableSet_lt (by fun_prop) measurable_const) w573381 hc₁ hc₂

end w387988.w304991

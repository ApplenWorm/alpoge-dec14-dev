module
public import P.M15985

@[expose] public section

noncomputable section
namespace w883580.w579144

open scoped BigOperators

variable {e al w353116 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace w892404

theorem w418971 : w853626 al w353116 = (1 - max (w868153 al w353116) 0) / 2 := by
  unfold w853626 w868153
  rcases le_total (2 * al - 1 - 2 * w353116) 0 with hg | hg
  · have h1 : (1 : ℝ) / 2 ≤ 1 - al + w353116 := by linarith
    rw [max_eq_right hg, min_eq_left h1]
    norm_num
  · have h1 : 1 - al + w353116 ≤ (1 : ℝ) / 2 := by linarith
    rw [max_eq_left hg, min_eq_right h1]
    ring

theorem w844051 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : 0 ≤ T e al w353116 ω i := by
  cases i with
  | zero =>
    have h1 := h.w658188
    have h2 := h.w851020
    have h3 := h.w882158 0
    have h4 := h.w174030
    simp only [T, w853626, w456816]
    exact le_min (le_min (by norm_num) (by linarith)) (by linarith)
  | succ i =>
    simp only [T]
    exact le_max_left _ _

theorem w935568 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : T e al w353116 ω i ≤ (1 - max (w868153 al w353116) 0) / 2 := by
  rw [← w418971]
  induction i with
  | zero =>
    simp only [T]
    exact min_le_left _ _
  | succ i ih =>
    simp only [T]
    exact max_le ((w844051 h i).trans ih) ((min_le_left _ _).trans ((min_le_left _ _).trans ih))

theorem w031653 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    T e al w353116 ω (i + 1) = max 0 (min (T e al w353116 ω i) (T e al w353116 ω i + ω i + ω (i + 1) - 2 * e)) := by
  have hT := w935568 h i
  have hs := h.w538826 i
  have key : min (T e al w353116 ω i) (T e al w353116 ω i + ω i + ω (i + 1) - 2 * e) ≤ ω (i + 1) + 1 - w456816 e := by
    by_contra hc
    push_neg at hc
    have h1 := hc.trans_le (min_le_left _ _)
    have h2 := hc.trans_le (min_le_right _ _)
    unfold w456816 at h1 h2
    linarith
  simp only [T]
  rw [min_right_comm, min_eq_left key]

theorem w247644 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : T e al w353116 ω (i + 1) ≤ T e al w353116 ω i := by
  rw [w031653 h]
  exact max_le (w844051 h i) (min_le_left _ _)

theorem w208166 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    0 ≤ w927159 e al w353116 ω i ∧ w927159 e al w353116 ω i ≤ T e al w353116 ω i := by
  have h0 := w844051 h i
  unfold w927159
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_min h0 h.w851020.le, min_le_left _ _⟩

theorem w915915 (h : v724991 e al w353116 ω n i₀) {i : ℕ} (hi : T e al w353116 ω i = 0) : w927159 e al w353116 ω i = 0 := by
  have := w208166 h i
  rw [hi] at this
  exact le_antisymm this.2 this.1

theorem w702459 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    q e al w353116 ω n i = w927159 e al w353116 ω i + T e al w353116 ω (i + 1) + q e al w353116 ω n (i + 1) := by
  unfold q
  by_cases w660186 : i + 1 < n
  · have hmem : i + 1 ∈ Finset.Ioo i n := Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self i, w660186⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have he : (Finset.Ioo i n).erase (i + 1) = Finset.Ioo (i + 1) n := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_Ioo]
      omega
    rw [he]
    ring
  · have hT : T e al w353116 ω (i + 1) = 0 := (w636524 h).2 _ (by omega)
    have h1 : ∑ l ∈ Finset.Ioo i n, (T e al w353116 ω l + w927159 e al w353116 ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    have h2 : ∑ l ∈ Finset.Ioo (i + 1) n, (T e al w353116 ω l + w927159 e al w353116 ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    rw [h1, h2, hT, w915915 h hT]
    ring

theorem w974351 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : 0 ≤ q e al w353116 ω n i := by
  unfold q
  exact add_nonneg (w208166 h i).1
    (Finset.sum_nonneg fun l _ => add_nonneg (w844051 h l) (w208166 h l).1)

theorem w504247 (h : v724991 e al w353116 ω n i₀) {j : ℕ} (hj : T e al w353116 ω j = 0) : q e al w353116 ω n j = 0 := by
  have hz : ∀ l, j ≤ l → T e al w353116 ω l = 0 := fun l hl =>
    le_antisymm ((antitone_nat_of_succ_le (w247644 h) hl).trans hj.le) (w844051 h l)
  unfold q
  rw [w915915 h hj, Finset.sum_eq_zero fun l hl => by
    rw [Finset.mem_Ioo] at hl
    rw [hz l hl.1.le, w915915 h (hz l hl.1.le), add_zero], add_zero]

theorem w499633 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    v463997 e al w353116 ω n i = q e al w353116 ω n (i + 1) + T e al w353116 ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al w353116 ω i - T e al w353116 ω (i + 1)) / 2 := by
  unfold v463997 a' c' p v918804
  rw [w702459 h i]
  ring

theorem w911713 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : c' e al w353116 ω n i ≤ a' e al w353116 ω n (i + 1) := by
  have hT := w935568 h i
  have hT' := w935568 h (i + 1)
  have hs := h.w538826 i
  unfold a' c' p v918804
  rw [w702459 h i]
  linarith

theorem w591466 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : w467756 e al w353116 ω n i = v463997 e al w353116 ω n i := by
  have := w911713 h i
  have hle : c' e al w353116 ω n i ≤ v463997 e al w353116 ω n i := by
    unfold v463997
    linarith
  unfold w467756
  exact max_eq_right hle

theorem w869355 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : w436240 e al w353116 ω n (i + 1) = v463997 e al w353116 ω n i := by
  have := w911713 h i
  have hle : v463997 e al w353116 ω n i ≤ a' e al w353116 ω n (i + 1) := by
    unfold v463997
    linarith
  simp only [w436240]
  exact min_eq_right hle

theorem w568780 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    max (v463997 e al w353116 ω n i - w456816 e) 0 = w848998 e al w353116 ω n i := by
  have hsucc := w031653 h i
  have h0 := w844051 h i
  have w094685 := w974351 h (i + 1)
  rw [w499633 h i]
  unfold w848998 w397505 w825613.w136937 w456816
  rw [w702459 h i]
  rcases le_or_gt 0 (ω i + ω (i + 1) - 2 * e) with hs | hs
  · have hT : T e al w353116 ω (i + 1) = T e al w353116 ω i := by
      rw [hsucc, min_eq_left (by linarith : T e al w353116 ω i ≤ T e al w353116 ω i + ω i + ω (i + 1) - 2 * e),
        max_eq_right h0]
    rw [hT]
    refine (max_eq_left ?_).trans ?_
    · linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (ω i + ω (i + 1)) / 2 - e)]
      ring
  · have hb : max ((ω i + ω (i + 1)) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    rw [hb]
    rcases le_or_gt 0 (T e al w353116 ω i + ω i + ω (i + 1) - 2 * e) with ht | ht
    · have hT : T e al w353116 ω (i + 1) = T e al w353116 ω i + ω i + ω (i + 1) - 2 * e := by
        rw [hsucc, min_eq_right (by linarith : T e al w353116 ω i + ω i + ω (i + 1) - 2 * e ≤ T e al w353116 ω i),
          max_eq_right ht]
      rw [hT]
      refine (max_eq_left ?_).trans ?_
      · linarith
      · ring
    · have hT : T e al w353116 ω (i + 1) = 0 := by
        rw [hsucc, min_eq_right (by linarith : T e al w353116 ω i + ω i + ω (i + 1) - 2 * e ≤ T e al w353116 ω i),
          max_eq_left ht.le]
      rw [hT, w504247 h hT]
      refine (max_eq_right ?_).trans ?_
      · linarith
      · ring

theorem w767163 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : w295574 e al w353116 ω n (i + 1) = w848998 e al w353116 ω n i := by
  unfold w295574 w848998 p v918804 w034423 w397505 w825613.w321511 w825613.w136937 w825613.w742702
  rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, w702459 h i]
  ring

theorem w412702 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : 1 / 2 ≤ v463997 e al w353116 ω n i := by
  rw [w499633 h i]
  have := w974351 h (i + 1)
  have := w844051 h (i + 1)
  have := w247644 h i
  have := h.w882158 i
  have := h.w882158 (i + 1)
  linarith

theorem w272252 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : v463997 e al w353116 ω n (i + 1) ≤ v463997 e al w353116 ω n i := by
  rw [w499633 h i, w499633 h (i + 1), w702459 h (i + 1)]
  have := (w208166 h (i + 1)).1
  have := w844051 h i
  have := w844051 h (i + 1 + 1)
  have := h.w010805 (show i ≤ i + 1 + 1 by omega)
  linarith

theorem w753532 (h : v724991 e al w353116 ω n i₀) : v463997 e al w353116 ω n 0 ≤ a' e al w353116 ω n 0 := by
  have := (w208166 h 0).1
  have := w844051 h (0 + 1)
  have := w935568 h 0
  have := le_max_right (w868153 al w353116) 0
  have := h.w010805 (Nat.zero_le (0 + 1))
  unfold v463997 a' c' p v918804
  rw [w702459 h 0]
  linarith

end w892404

end w883580.w579144

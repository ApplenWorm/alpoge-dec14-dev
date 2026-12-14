module
public import P.M15985
import P.M54570

@[expose] public section

noncomputable section
namespace w883580.w579144

open scoped BigOperators

variable {e al w353116 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem w711526 (h : v724991 e al w353116 ω n i₀) (i : ℕ) (hi : i < n) :
    1 / 2 ≤ w436240 e al w353116 ω n i ∧ 1 / 2 ≤ w467756 e al w353116 ω n i ∧ w467756 e al w353116 ω n i ≤ w436240 e al w353116 ω n i ∧
      w436240 e al w353116 ω n (i + 1) ≤ w467756 e al w353116 ω n i := by
  have hY : w467756 e al w353116 ω n i = v463997 e al w353116 ω n i := w892404.w591466 h i
  have hXY : w467756 e al w353116 ω n i ≤ w436240 e al w353116 ω n i := by
    rw [hY]
    cases i with
    | zero =>
      simp only [w436240]
      exact w892404.w753532 h
    | succ j =>
      rw [w892404.w869355 h j]
      exact w892404.w272252 h j
  have hm := w892404.w412702 h i
  refine ⟨by linarith, by rw [hY]; exact hm, hXY, (w892404.w869355 h i).le.trans hY.ge⟩

theorem w522108 (h : v724991 e al w353116 ω n i₀) : w436240 e al w353116 ω n n = 1 / 2 := by
  have hn := h.w917391
  have he := h.w126749
  have hn3 : i₀ + 3 ≤ n := by
    have : (0 : ℝ) < 1 / (2 * e) := by positivity
    exact_mod_cast (show ((i₀ + 3 : ℕ) : ℝ) ≤ n by push_cast; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTm : T e al w353116 ω m = 0 := (w636524 h).2 m (by omega)
  have w524431 : T e al w353116 ω (m + 1) = 0 := (w636524 h).2 (m + 1) (by omega)
  rw [w892404.w869355 h m, w892404.w499633 h m, hTm, w524431, w892404.w504247 h w524431, h.w052129 m (by omega),
    h.w052129 (m + 1) (by omega)]
  norm_num

theorem w621444 (h : v724991 e al w353116 ω n i₀) (i : ℕ) (hi : i < n) :
    max (w436240 e al w353116 ω n i - w456816 e) 0 = w295574 e al w353116 ω n i ∧ max (w467756 e al w353116 ω n i - w456816 e) 0 = w848998 e al w353116 ω n i := by
  refine ⟨?_, by rw [w892404.w591466 h i]; exact w892404.w568780 h i⟩
  cases i with
  | zero =>
    simp only [w436240]
    exact w892404.w123806 h
  | succ j => rw [w892404.w869355 h j, w892404.w568780 h j, w892404.w767163 h j]

theorem w547637 (h : v724991 e al w353116 ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al w353116 ω n i ∧ d e al w353116 ω n i ≤ 1 := by
  rw [w892404.v472062]
  have hk := w892404.w208166 h i
  have hT := w892404.w935568 h i
  have hb := (w213000 h i).1
  have hs := (w024791 h i).1
  unfold v918804
  constructor <;> linarith

theorem w832067 (h : v724991 e al w353116 ω n i₀) (i : ℕ) (hi : i < n) {r : ℝ} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al w353116 ω n i) r - d e al w353116 ω n i - 2 * w353116) 0 =
      v918804 e al w353116 ω i + w034423 e al w353116 ω i - w397505 e ω i := by
  have hd := w547637 h i hi
  have w159613 : min (d e al w353116 ω n i) r = min (d e al w353116 ω n i) al := by
    rcases le_total r 1 with h1 | h1
    · congr 1
      rw [← hra, min_eq_right h1]
    · have w789970 : al = 1 := by rw [← hra, min_eq_left h1]
      rw [min_eq_left (hd.2.trans  h1)]
      exact (min_eq_left (hd.2.trans w789970.ge)).symm
  rw [w159613, (w892404.w481112 h i hd.2).1]
  ring

theorem w024897 (h : v724991 e al w353116 ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < v918804 e al w353116 ω i) :
    w927159 e al w353116 ω i = w353116 ∧ d e al w353116 ω n i ≤ al :=
  (w892404.w481112 h i (w547637 h i hi).2).2 ht

end w883580.w579144

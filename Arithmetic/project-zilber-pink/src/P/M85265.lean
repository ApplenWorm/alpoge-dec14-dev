module
public import Mathlib
public import P.M56185

@[expose] public section

noncomputable section
namespace w883580.w579144

open scoped BigOperators

variable (e al w353116 : ℝ) (ω : ℕ → ℝ) (n : ℕ)

def w456816 : ℝ := 1 / 2 + e

def w868153 : ℝ := 2 * al - 1 - 2 * w353116

def w853626 : ℝ := min (1 / 2) (1 - al + w353116)

def T : ℕ → ℝ
  | 0 => min (w853626 al w353116) (ω 0 + 1 - w456816 e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - w456816 e)) (T i + ω i + ω (i + 1) - 2 * e))

def w927159 (i : ℕ) : ℝ := if al - w353116 < T e al w353116 ω i then T e al w353116 ω i else min (T e al w353116 ω i) w353116

def v918804 (i : ℕ) : ℝ := T e al w353116 ω i - w927159 e al w353116 ω i

def q (i : ℕ) : ℝ := w927159 e al w353116 ω i + ∑ l ∈ Finset.Ioo i n, (T e al w353116 ω l + w927159 e al w353116 ω l)

def p (i : ℕ) : ℝ := q e al w353116 ω n i + v918804 e al w353116 ω i

def a' (i : ℕ) : ℝ := ω i + 1 + q e al w353116 ω n i

def c' (i : ℕ) : ℝ := ω i + p e al w353116 ω n i

def v463997 (i : ℕ) : ℝ := (a' e al w353116 ω n (i + 1) + c' e al w353116 ω n i) / 2

def w436240 : ℕ → ℝ
  | 0 => a' e al w353116 ω n 0
  | i + 1 => min (a' e al w353116 ω n (i + 1)) (v463997 e al w353116 ω n i)

def w467756 (i : ℕ) : ℝ := max (c' e al w353116 ω n i) (v463997 e al w353116 ω n i)

def w034423 (i : ℕ) : ℝ := w825613.w321511 (w868153 al w353116) e ω i

def w397505 (i : ℕ) : ℝ := w825613.w136937 e ω i

def w295574 (i : ℕ) : ℝ := p e al w353116 ω n i + w034423 e al w353116 ω i + w927159 e al w353116 ω i

def w848998 (i : ℕ) : ℝ := q e al w353116 ω n i + w397505 e ω i - w927159 e al w353116 ω i

def d (i : ℕ) : ℝ := w295574 e al w353116 ω n i - w848998 e al w353116 ω n i

structure v724991 (i₀ : ℕ) : Prop where
  w126749 : 0 < e
  w174030 : e ≤ 1 / 4
  w662237 : 0 ≤ al
  w658188 : al ≤ 1
  w851020 : 0 < w353116
  w882158 : ∀ i, 0 ≤ ω i
  w010805 : Antitone ω
  w052129 : ∀ i, i₀ ≤ i → ω i = 0
  w538826 : ∀ i, ω i ≤ ω (i + 1) + max (w868153 al w353116) 0
  w917391 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n


end w883580.w579144

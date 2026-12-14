import P.M69152

section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959

def w265872 (q t : ℕ) : ℕ := 6 * q * (t + 1)
def w246861 (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def w160667 (s m κ d q t : ℕ) : ℕ := w336478 d q (w265872 q t) s (w246861 s q t) m κ

def w726179 (q r : ℕ) (h o A J : ℝ) (w : w667447 r → ℝ) (x : w667447 r) : ℝ :=
  if x = w667447.w136368 ∨ x = w667447.v198511 then (h + o) / J
  else if x = w667447.beta then (q * h - A + o) / (r * J)
  else if x = w667447.v537254 then (A + o) / J else w x

def w618599 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * w182598 q m + 9 * d * q) * h

def w699090 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : w667447 (w265872 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * w701306 q s (w246861 s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤
        (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ w911179 d q (w265872 q t) s (w246861 s q t) m κ
        (w726179 q (w265872 q t) h o A (w618599 d q m h) w) 0 ∧
    w911179 d q (w265872 q t) s (w246861 s q t) m κ
        (w726179 q (w265872 q t) h o A (w618599 d q m h) w) 0 +
        1 / (w160667 s m κ d q t : ℝ) ≤
      w798814 s (w246861 s q t) m *
        (d * (w182598 q m * (h - o) + (1 - 2 / (w265872 q t : ℝ)) * A - N - o) / w618599 d q m h)

def w876514 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : w667447 (w265872 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
      8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ w911179 d q (w265872 q t) s (w246861 s q t) m κ
          (w726179 q (w265872 q t) h o A (w618599 d q m h) w) j ∧
      w911179 d q (w265872 q t) s (w246861 s q t) m κ
          (w726179 q (w265872 q t) h o A (w618599 d q m h) w) j +
          1 / (w160667 s m κ d q t : ℝ) ≤
        w318563 d q s (w246861 s q t) m κ j * (d * (h - o) / w618599 d q m h)

def w592813 : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, w318563 d q s (w246861 s q t) m κ j ≤ w160667 s m κ d q t) ∧
    Fintype.card (w667447 (w265872 q t)) ≤ w160667 s m κ d q t ∧ 5 ≤ w160667 s m κ d q t ∧ d + 1 ≤
        w160667 s m κ d q t ∧
    m + 1 ≤ w160667 s m κ d q t ∧ q + (w265872 q t) ^ 4 + w182598 q m + 1 ≤ w160667 s m κ d q t ∧
    2 ≤ w265872 q t ∧ 5 * s + 2 ≤ w246861 s q t ∧
    10 * d * (2 * w182598 q m + 9 * d * q) ≤ w160667 s m κ d q t

end w439130.w000119

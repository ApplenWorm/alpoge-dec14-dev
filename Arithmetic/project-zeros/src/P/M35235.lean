module

public import P.M03686

@[expose] public section

noncomputable section

namespace w920300.w953319

open w883580

def w552118 (a : ℝ) (cH : ℕ) : ℝ := (a + 12) * cH + 10 * (a + 8)

def w808377 (d q₀ : ℕ) (x a : ℝ) : ℝ := (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30))

def w419642 (x a : ℝ) : ℕ := ⌈x ^ (2 * (a + 30))⌉₊

def w084488 (x a : ℝ) (P : ℕ) : ℕ := ⌈Real.log P * x ^ (a + 30)⌉₊

def w317252 (x a : ℝ) (q₀ P : ℕ) : ℕ := w084488 x a P + ⌈3 * w084488 x a P * Real.log q₀ / Real.log P⌉₊

def w659629 (x a : ℝ) (P : ℕ) : ℝ := Real.log P / (w419642 x a * w084488 x a P)

def w647552 (h x : ℝ) (q₀ : ℕ) : ℝ := h * x / (q₀ : ℝ) ^ 3

def w312371 (x a h : ℝ) (q₀ P : ℕ) (hβ : 0 < w647552 h x q₀) (hη : 0 < w659629 x a P)
    (w018422 : w659629 x a P ≤ 1 / 50) : w566519 :=
  ⟨w647552 h x q₀, w659629 x a P, w419642 x a * w317252 x a q₀ P, hβ, hη, w018422⟩

def w970537 (lo : ℝ) (P : ℕ) : ℕ := ⌈Real.log (lo ^ 2) / Real.log P⌉₊

def w316942 (x η' : ℝ) (q₀ : ℕ) : ℕ := ⌈Real.log ((q₀ : ℝ) ^ 2 / x) / η'⌉₊

def w637693 (x η' h : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h) (hη : 0 < η') (w018422 : η' ≤ 1 / 50) : w566519 :=
  ⟨h * Real.exp (-(w316942 x η' q₀ * η')), η', w316942 x η' q₀ + K₁, mul_pos hh (Real.exp_pos _), hη, w018422⟩

end w920300.w953319

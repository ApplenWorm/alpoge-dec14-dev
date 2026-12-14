module

public import P.M17872
public import P.M23067
public import P.M91135
public import P.M59365
public import P.M88703

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w762090 {w : w883580.w178017} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] {k : ℕ}
    {ν : Fin k → ℤ} (hν : Function.Injective ν) (ha : e.w077896 a q) (wi : ℤ) (hk : 0 < k)
    (w167635 : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) {t : ℝ≥0} {R' R'' : ℕ}
    {y y' : w889322 w (Box q)} {o' d : ℝ} (ht : 0 < t) (hR : R' ≤ R'')
    (hy : ∀ v, w790130 (e.v049779 (ν v) y) (R' / t) o') (hy' : ∀ v, w790130 (e.v049779 (ν v) y') (R'' / t) o')
    (hd : w623087 y y' d) :
    w623087 (e.w066707 hν wi t R' ha y) (e.w066707 hν wi t R'' ha y') (d + 4 * o' + 10 / t) := by
  have hcp : w318935 ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v h => w167635 v ?_⟩
    linear_combination h
  have h1 := w046047 hν hcp hk ht hR (fun v => e.v049779 (ν v) y) hy
  have w833458 : ∀ v, w623087 (e.v049779 (ν v) y) (e.v049779 (ν v) y') d := fun v =>
    (hd.v663963 (e.w259327 (ν v))).w062687 1 (e.w602819 (ν v))
  have h2 := w623087.w482450 hν hcp hk ht R'' w833458
  have h3 : w623087 (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.v049779 (ν v) y)
      (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => e.v049779 (ν v) y') (d + 4 * o' + 10 / t) := by
    intro X hX
    have w846707 : (0 : ℝ) ≤ 4 / (t : ℝ) := div_nonneg (by norm_num) t.2
    have := (dist_triangle _ _ _).trans (add_le_add (h1 X hX) (h2 X hX))
    have w754179 : (10 : ℝ) / t = 4 / t + 2 / t + 4 / t := by ring
    linarith
  exact ((h3.v663963 (e.w142416 ha wi)).w062687 1 (e.w898953 a wi)).v815277 1 e.w011110 e.w130215

end w920300.w502244

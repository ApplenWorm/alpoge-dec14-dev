module

public import P.M45275
public import P.M35879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w917861 {w : w883580.w178017} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {t : ℝ≥0} (ht : 1 ≤ t) {R' : ℕ} {y : w889322 w (Box q)} {R D o z S S₁ w480636 : ℝ}
    (hr : v477383.w142918 S S₁ w480636) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : v542217 y R D o)
    (hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * w480636) + 4 ≤ R')
    (X₀ : w131897 → Box q) (w640087 : w369767 X₀) :
    ∃ (w882505 : Fin k → w.A.M.F) (hz : ∀ v, w904492.w327685 (w882505 v) R'), (∀ v, w.A.w152852 (w882505 v)) ∧
      (∀ v, w.d.D (w882505 v) ≤ t * (D + S₁ ^ 6 * Real.log S)) ∧
      (∀ v, dist (w882505 v) (t • (e.v049779 (ν v) y).Y X₀) ≤ t * (o + 3 * w480636) + 4) ∧
      ∀ pt : ℤ × ℤ, w318935 ν pt →
        v542217 (w482450 hν pt t R' fun v => e.v049779 (ν v) y) (R' / t + o + 3 * w480636 + 5 / t)
          (w.d.D ((w480057 hν w882505 R' hz).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 3 * w480636 + 10 / t) := by
  obtain ⟨w882505, hzI, hfin, w378312, hdist, w459568⟩ := w083436 hk hν ht (R₀ := R')
    (z := fun v => e.v049779 (ν v) y) (fun v => w841605 e (ν v) hr hq hz hM hR hD h)
    (le_of_eq_of_le (by ring) hR') X₀ w640087
  refine ⟨w882505, hzI, hfin, w378312, hdist, fun pt w167635 => ?_⟩
  have e1 : (R' : ℝ) / t + o + 3 * w480636 + 5 / t = R' / t + (o + 3 * w480636) + 5 / t := by ring
  rw [e1]
  exact w459568 pt w167635

end w920300.w502244.w767491

module
public import P.M54296
public import P.M53687
import P.M67128
import P.M30227
import P.M07097
import P.M10674
import P.M99878
import P.M59505
import P.M88122
import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w947691

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

private theorem w473330 {w : w883580.w178017} {u : w.A.M.F} {R : ℕ} (hu : w032032 u (R : ℝ)) :
    u.v311397 (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply w560912.ext
  funext a
  rw [w560912.w664324]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

private theorem w033026 {w : w883580.w178017} {u x : w.A.M.F} {R : ℕ} (hu : w904492.w327685 u R) {e : ℝ}
    (w960908 : dist u x ≤ e) : dist u (w904492.w381057 R x) ≤ e + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w316332 : dist (x.v311397 (R : ℝ≥0)) (w904492.w381057 R x) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos (x.v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist u (x.v311397 (R : ℝ≥0)) ≤ e := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul u x
    rw [w473330 (w883580.w165265 hu)] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans w960908
  linarith [dist_triangle u (x.v311397 (R : ℝ≥0)) (w904492.w381057 R x)]

theorem w735753 {w : w883580.w178017} {x : w.A.M.F} {ρ B o : ℝ} (h : w.v090508 x ρ B o) {t : ℝ≥0} (ht : 1 ≤ t)
    {R : ℕ} (hR : t * (ρ + o) + 4 ≤ R) :
    ∃ z : w.A.M.F, w904492.w327685 z R ∧ w.A.w152852 z ∧ w.d.D z ≤ t * B ∧ dist z (t • x) ≤ t * o + 4 ∧
      dist z (w904492.w381057 R (t • x)) ≤ 3 * (t * o) + 10 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  obtain ⟨y, hy, hyx⟩ := h
  have w038255 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have w846707 : (0 : ℝ) < t := by linarith
  have ho : 0 ≤ o := dist_nonneg.trans hyx
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg w846707.le ho
  have w981542 : (t : ℝ) * ρ + 2 * 1 ≤ R := by
    have := mul_add (t : ℝ) ρ o
    linarith
  obtain ⟨u, hfin, w113729, hD, hdist, -⟩ := IsRat.v189190 w.w727006 (hy.smul w.w727006 t) (δ := 1)
    (R' := (R : ℝ)) one_pos w981542
  have hz : w904492.w327685 u R := by
    obtain ⟨hs, hr⟩ := w113729
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R : ℝ) + 1) (by linarith)
  have w752278 : dist u (t • x) ≤ t * o + 2 := by
    have h1 : dist (t • y) (t • x) ≤ t * o := by
      rw [w903466.v039638]
      exact mul_le_mul_of_nonneg_left hyx t.2
    linarith [dist_triangle u (t • y) (t • x)]
  have hint := w033026 hz w752278
  exact ⟨u, hz, hfin, hD, by linarith, by linarith⟩

end w920300.v307400.w947691

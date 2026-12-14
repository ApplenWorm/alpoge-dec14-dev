import P.M74285
import P.M42762

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w827872

theorem w999721 {K : Type} [Field K] {W : w058570 K} {u v : W.M.F} {d : ℝ}
    (h : w225675 v ^ 2 - d * w225675 v ≤ w530770 v u) : dist u v ^ 2 ≤ w225675 u ^ 2 - w225675 v ^ 2 + 2 * d * w225675 v := by
  rw [w530770, dist_comm] at h
  linarith

end w827872

open w827872 in
theorem w599500 : w827872 := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo w974735 hν E hE
  set a := w225675 (L.G j E)
  set b := w225675 (L'.G j E)
  have ha : a ^ 2 = j * v489123 η := (L.good j).w803044 h hE
  have hb : b ^ 2 = j * v489123 η' := (L'.good j).w803044 h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have w055743 : 0 ≤ b := dist_nonneg
  have w350689 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := w647718 hy (w352282.w238697 (L.good j).w228972 l) w974735 hE
  rw [w889675] at hn
  have hp0 : w225675 (w962033 (y E)) ≤ ν := hν E hE
  have w143865 : 0 ≤ w225675 (y E) := dist_nonneg
  have hp1 : 0 ≤ w225675 (w962033 (y E)) := dist_nonneg
  have hip := w504155 (w352282.w238697 (L'.good j).w228972 l) (((L'.good j).w963061 h').smul l) hE.1
    (f := id) hE (hy.v062926 hE) (w405072.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ w225675 (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, w889675] using w999721 hip
  obtain ⟨E', w745764, ind⟩ := w264918 (ZMod (p ^ j)) hE.1
  have w579870 : 0 ≤ d := dist_nonneg.trans (hlo E' E (w250976.2 ⟨w745764, hE, ind⟩))
  have hsq : w225675 (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ w143865 (by linarith) 2
  have w456038 : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have w475049 : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl w579870) (by linarith)
  have w303567 : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end w439130.E.w999802

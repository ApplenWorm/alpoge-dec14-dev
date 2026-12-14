import P.M41573
import P.M10528
import P.M51623

namespace w439130.v850939.w270966

open w351061 w387988 w387988.w593100 w387988.w875162

theorem w924095 : w113605 := w869032 w532041

theorem w580289 : w293809 :=
  have hn := w190062 w532041
  w009085 w994097
    (w724786 w504086) w962213
    (w489599
      (w245565 w352910
        (w466123 w924095 hn w714502)
        w583420 w935893)
      (w243323 w352910 w924095 hn w703691))

theorem w682452 (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : p.Prime) (h3 : 3 ≤ p) (h : ¬ w763110 W p) :
    w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + 80 := by
  simpa [w452801] using w032504 F W p hΔ hp h3 h

def w387805 (d n : ℕ) : ℕ := 2 ^ 2 ^ (2500 * 2 ^ d * (n + 2))

theorem w167905 (d n : ℕ) : w588642 d (1 / (n + 1)) (w387805 d n) := w439130.w230949 d n

theorem w567846 (d : ℕ) : w588642 d (1 / 100) (w387805 d 99) := by
  have h := w167905 d 99
  norm_num at h ⊢
  exact h

def bound (d D : ℕ) : ℕ := w266255 (10 ^ 700) 120 d (w387805 d 99) D

theorem w144476 (hS : w311023) (hI : w212785) (hF : w731494)
    (hE : w482588) : w716228 bound ∧ w856922 (bound 1 1) :=
  w113128 hS hI hF hE _ w567846

end w439130.v850939.w270966

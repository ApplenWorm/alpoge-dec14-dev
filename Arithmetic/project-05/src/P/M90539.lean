import P.M06603
import P.M35511
import P.M29567
import P.M31424
import P.M69573
import P.M42996
import P.M04532
import P.M49760
import P.M57682
import P.M73724
import P.M26257
import P.M33386

namespace w439130.v861911

open MvPolynomial w418408

private def w807820 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | q + 1, m => w807820 q (m ^ 2) + m - 1

private theorem w658705 : ∀ q m, 0 < m → 0 < w807820 q m
  | 0, _, _ => Nat.one_pos
  | q + 1, m, hm => by
    have := w658705 q (m ^ 2) (pow_pos hm 2)
    simp only [w807820]
    omega

private theorem w905003 : ∀ q m, 0 < m → w807820 q m ≤ q * m ^ 2 ^ q + 1
  | 0, _, _ => by simp [w807820]
  | q + 1, m, hm => by
    have ih := w905003 q (m ^ 2) (pow_pos hm 2)
    have w462571 : (m ^ 2) ^ 2 ^ q = m ^ 2 ^ (q + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    have hle : m ≤ m ^ 2 ^ (q + 1) := Nat.le_self_pow (pow_ne_zero _ two_ne_zero) m
    rw [w462571] at ih
    simp only [w807820]
    rw [add_mul, one_mul]
    omega

private theorem w711189 : ∀ q m, 0 < m → w878673 q m (w807820 q m)
  | 0, m, _ => w778004 m
  | q + 1, m, hm =>
    w604009 w072207 q m _
      (w893343 w494265 w055750 w118145 w487718 w496137 w976814 q m _ hm
        (w658705 q (m ^ 2) (pow_pos hm 2)) (w711189 q (m ^ 2) (pow_pos hm 2)))

theorem w199731 : v715517 := by
  intro q m ι K _ _ _ f hf hz g hg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases q with
    | zero => exact w778004 0 ι K f hf hz g (by simpa [w032286] using hg)
    | succ q => exact w562347 q _ ι K f hf hz g hg
  · exact w494265 K q (w807820 q m) (w032286 q m) _ (w905003 q m hm)
      (fun g' hg' => w711189 q m hm ι K f hf hz g' hg') g hg

end w439130.v861911

import P.M83255
import P.M11848

namespace w439130.F
open NumberField Module w439130.v896959

theorem w044459 : w650560 := fun F _ _ => w439130.v896959.w421693 F

theorem w422037 (d r : ℕ) : (5 : ℝ) ≤ w288696 d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ w288696 d r := by
    simp only [w288696, w859182]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h

theorem w660624 (w114902 : w650560) (w259668 : v992012) (w095577 : w673210) : w797187 w288696 := by
  intro F _ _ d r hd hr δ x w522544 hδ1 _ _ w328243 w619423
  subst hd
  have hl : 1 ≤ w627752 F := w114902 F
  have h5 : (5 : ℝ) ≤ w288696 (finrank ℚ F) r * w627752 F :=
    le_trans (w422037 _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, w966046, hX1, w244328, w912682, w393345⟩ := w259668 F x δ w522544.le hδ1 w328243 (le_trans h5 w619423)
  obtain ⟨z, hz⟩ := w095577 F r hr (δ / 2 ^ (finrank ℚ F + 2)) X w966046 hX1 w244328 w393345 (le_trans w619423 w912682)
  exact ⟨w351061.ht X, z, w912682, hz⟩

theorem w873388 (w831082 : w796095) (hU : w370919) (hL : w147572) : w556720 := by
  intro F _ _ r hr δ X R w544230 hg w619423
  obtain ⟨w264725, w618570, hunit, w740289⟩ := hU F r hr X R w544230 w619423
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R w544230 hg w619423
  exact ⟨w831082 F r R, ⟨hc, hm⟩, w264725, w618570, hunit, w740289, hnc, hlo, hhi⟩

theorem w591589 (hR : w321777) (hS : w556720) : w673210 := by
  intro F _ _ r hr δ X w966046 hX1 w244328 hg w619423
  obtain ⟨R, w544230⟩ := hR F r hr X w966046 hX1 w244328
  exact ⟨w153449 R, hS F r hr δ X R w544230 hg w619423⟩

theorem w582175 (w998525 : w287648) (hMk : w093795) (w368621 : w912693) (w489504 : w043987)
    (hSo : w475321) (w670538 : v727225) (hHL : w339979) (hPN : w678830) (w528673 : w332918) (w831082 : w796095)
    (w550723 : w674207) (w259668 : w959243) (w188411 : w496733) (hSp : w881934) (w679236 : w511393)
    (w513141 : w139076) (hSU : w420866) (w862524 : w987050) : w797187 w288696 :=
  w660624 w044459 (w259668 (w550723 hHL) hPN w528673)
    (w591589 (w513141 (w188411 hMk w368621 w998525) w489504 (hSp hSo hMk w998525) (w679236 hMk w998525) w670538) (w873388 w831082 (hSU w998525) (w862524 w998525)))

end w439130.F

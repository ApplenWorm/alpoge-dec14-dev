module
public import P.M32268
public import P.M35949

@[expose] public section

noncomputable section

namespace w439130.w409989.w451509

open w643160

namespace w158742

theorem w292861 (c : ℕ → ℕ → ℕ) (k : ℕ) : 1 ≤ w439628 c k := by
  unfold w439628
  omega

theorem w472579 (k : ℕ) : 10 ≤ w938845 k := by
  unfold w938845
  omega

theorem w336131 (k : ℕ) : 5 * (20 * (60 * k : ℝ)) ^ k ≤ (w159980 k : ℝ) := by
  have h : (20 * (60 * k : ℝ)) = 1200 * k := by ring
  have hpos : (0 : ℝ) ≤ 2 * (w938845 k : ℝ) ^ k := by positivity
  unfold w159980
  push_cast
  rw [h]
  linarith

theorem w566423 (k : ℕ) : 2 * (w938845 k : ℝ) ^ k ≤ (w159980 k : ℝ) := by
  have hpos : (0 : ℝ) ≤ 5 * (1200 * k : ℝ) ^ k := by positivity
  unfold w159980
  push_cast
  linarith

end w158742

open w158742 in
theorem w633517 : w158742 := by
  intro c hB w829054 w384468 hInv k hk x t hx ht
  have hx1 : 1 ≤ x := (w292861 c k).trans hx
  rw [w116088]
  have w217079 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have w912956 : (0 : ℝ) ≤ x := by positivity
  by_cases w654578 : w938845 k ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          w576156 w829054 w384468 hInv k (w439628 c k) (w938845 k) (hB k hk) x t hx hx1
            w654578 ((w472579 k).trans w654578)
      _ ≤ _ := by gcongr; exact w336131 k
  · have hc : ((w736364 x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast w834349 x t hx1
    have w256465 : (t : ℝ) ^ k ≤ (w938845 k : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ w938845 k)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * (w938845 k : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ w217079]
          nlinarith
      _ ≤ _ := by gcongr; exact w566423 k

end w439130.w409989.w451509

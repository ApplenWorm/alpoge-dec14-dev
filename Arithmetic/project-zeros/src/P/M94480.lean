module

public import P.M48366
public import P.M08298
public import P.M19271
public import P.M89781
public import P.M65838

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem w831460 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.w514595 sc Q a)
    (ζ ζ' : w551197 w sc q a) : w623087 ζ.tow889322 ζ'.tow889322 (2 / sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have w098450 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.sq_sqrt (le_trans zero_le_one w857782)
    have hs0 := Real.sqrt_nonneg sc.T
    nlinarith
  have w895695 : Real.log Q ≤ sc.T / 2 := w869645.trans w098450
  intro X hX
  obtain ⟨B, w955620, hBX⟩ := w080701.w264918 (ZMod Q) hX.1
  have w698812 : w369767 (v908891 B X) := w250976.2 ⟨w955620, hX, hBX⟩
  have h1 := ζ.cell Q hQ w895695 _J B X w698812
  have h2 := ζ'.cell Q hQ w895695 _J B X w698812
  have hm : (ζ.Y X).v463997 = 0 := ζ.mean X hX
  have hm' : (ζ'.Y X).v463997 = 0 := ζ'.mean X hX
  have hmm : (ζ.Y X ⊞₂ ζ'.Y X).v463997 = 0 := by rw [w560912.w115079, hm, hm', add_zero]
  have hc := w920300.v476208.w447736 w.A.tow058570 hX.1 w955620.1 hBX.symm (w518011 (A := w.A) hm)
    (w518011 (A := w.A) hm') (w518011 (A := w.A) hmm) (ζ.fix X hX) (ζ'.fix X hX) 1
  simp only [one_smul] at hc
  show dist (ζ.Y X) (ζ'.Y X) ≤ 2 / sc.T
  rw [← hc]
  calc dist (ζ.Y X ⊞₂ w851296 w.A.tow058570 B) (ζ'.Y X ⊞₂ w851296 w.A.tow058570 B)
      ≤ dist (ζ.Y X ⊞₂ w851296 w.A.tow058570 B) (_J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B) +
        dist (_J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B) (ζ'.Y X ⊞₂ w851296 w.A.tow058570 B) :=
        dist_triangle _ _ _
    _ ≤ 1 / sc.T + 1 / sc.T := add_le_add (by rw [dist_comm]; exact h1) h2
    _ = 2 / sc.T := by ring

end w920300.w648824

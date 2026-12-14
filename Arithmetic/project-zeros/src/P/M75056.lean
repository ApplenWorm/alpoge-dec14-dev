module

public import P.M23050
public import P.M25156
public import P.M74261
public import P.M10499
public import P.M41967

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.w233765

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace w866836

theorem w491016 {Q : ℕ} (y : ZMod q) :
    ((((-1 - y).val : ℤ)) : ZMod Q) = (q : ZMod Q) - 1 - (((y.val : ℤ)) : ZMod Q) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hm1 : ((-1 : ZMod q)).val = q - 1 := by
    have e : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hq, ZMod.natCast_self]
      ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
  have h := ZMod.val_add y (-1 - y)
  rw [show y + (-1 - y) = -1 by ring, hm1] at h
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt (-1 - y)
  have hsum : (-1 - y).val + y.val + 1 = q := by
    by_cases hs : y.val + (-1 - y).val < q
    · rw [Nat.mod_eq_of_lt hs] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hc := congrArg (Nat.cast : ℕ → ZMod Q) hsum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  rw [Int.cast_natCast, Int.cast_natCast]
  linear_combination hc

end w866836

theorem w687558 (hT : w648824.w841544 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.w514595 sc Q a) {ζ : w551197 w sc q a} (hζ : w648824.w464626 ζ)
    {Y : w131897 → ZMod q} (hY : w369767 Y) :
    dist (ζ.Y fun o => -1 - Y o) (ζ.Y Y) ≤ 2 / sc.T + 100 * sc.e := by
  classical
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have w389186 : Real.log Q ≤ sc.T / 2 := by
    have h1 := w261272.w341620 hT
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670 _
    linarith
  obtain ⟨B, hB, w166854⟩ := w264918 (ZMod Q) hY.1
  obtain ⟨w525751, w163711⟩ := Indep.w381272 hY w166854.symm fun _ : ZMod Q => Equiv.subLeft (-1 : ZMod q)
  obtain ⟨Y', w802602⟩ : ∃ Y' : w131897 → ZMod q, Y' = fun o => -1 - Y o := ⟨_, rfl⟩
  have w059308 : w369767 Y' := by rw [w802602]; exact w525751
  have w712783 : Indep Y' B := by rw [w802602]; exact w163711
  obtain ⟨w213914, w525948⟩ := Indep.w381272 hB w166854 fun _ : ZMod q => Equiv.subLeft (1 - (q : ZMod Q))
  obtain ⟨B', w162204⟩ : ∃ B' : w131897 → ZMod Q, B' = fun o => 1 - (q : ZMod Q) - B o := ⟨_, rfl⟩
  have w630341 : w369767 B' := by rw [w162204]; exact w213914
  have w171935 : Indep B' Y := by rw [w162204]; exact w525948
  obtain ⟨w406998, -⟩ := Indep.w381272 w630341 w171935 fun y : ZMod q => Equiv.addRight (((y.val : ℤ)) : ZMod Q)
  have w527354 : w369767 (v156606 B' (w136914 Y)) := w406998
  have w267860 : w369767 (v908891 B' Y) := w250976.2 ⟨w630341, hY, w171935⟩
  have w305176 : w369767 (v908891 B Y') := w250976.2 ⟨hB, w059308, w712783.symm⟩
  have hshift : v156606 B (w136914 Y') = fun o => -(v156606 B' (w136914 Y) o) := by
    rw [w802602, w162204]
    funext o
    simp only [v156606, w136914]
    rw [w866836.w491016]
    ring
  have w707145 : w851296 w.A.tow058570 B' = w851296 w.A.tow058570 B := by
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · rw [w162204]
      exact congrArg (fun b => 1 - (q : ZMod Q) - b) h
    · rw [w162204] at h
      simpa only [sub_right_inj] using h
  set w920562 := w851296 w.A.tow058570 B with w768197
  have c1 : dist (_J.Y (v156606 B (w136914 Y')) ⊞₂ w920562) (ζ.Y Y' ⊞₂ w920562) ≤ 1 / sc.T := ζ.cell Q hQ w389186 _J B Y' w305176
  have c2 := ζ.cell Q hQ w389186 _J B' Y w267860
  rw [w707145] at c2
  have w915672 := w116026 hT w869645 _J w527354
  rw [← hshift] at w915672
  have w688658 : dist (_J.Y (v156606 B (w136914 Y')) ⊞₂ w920562) (_J.Y (v156606 B' (w136914 Y)) ⊞₂ w920562) ≤ 100 * sc.e := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact w915672
  have key : dist (ζ.Y Y' ⊞₂ w920562) (ζ.Y Y ⊞₂ w920562) ≤ 2 / sc.T + 100 * sc.e := by
    have t := dist_triangle4 (ζ.Y Y' ⊞₂ w920562) (_J.Y (v156606 B (w136914 Y')) ⊞₂ w920562) (_J.Y (v156606 B' (w136914 Y)) ⊞₂ w920562)
      (ζ.Y Y ⊞₂ w920562)
    rw [dist_comm] at c1
    have h2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [h2]
    linarith
  have w523858 : w704569 Y' Y := by
    intro ω ω' h
    rw [w802602]
    exact congrArg (fun y => -1 - y) h
  have fx : v050344 Y (ζ.Y Y') := w678941.w858294 w523858 (ζ.fix Y' w059308)
  have fx' : v050344 Y (ζ.Y Y) := ζ.fix Y hY
  have hc := w128941 (w := w) w166854.symm (ζ.mean Y' w059308) (ζ.mean Y hY) fx fx' (w866599 hB.1)
  rw [hc, w802602] at key
  exact key

end w920300.v193216.w523470.w405892

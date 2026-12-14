import P.M15701
import P.M27608

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w056784.C.w496632
open w810138 w299695 w299695.w061498 Matrix Complex Finset
open w810138.w468798 (w541248 w612121 sym w074208)
variable {g : ℕ}

theorem w809892 {p : w300491 g} (h : p.IsSymm) : sym (w074208 p) = p := Matrix.ext fun i j =>
  (le_total i j).elim (fun l => w576719 _ l) fun l => (w437025 _ i j).trans ((w576719 _ l).trans (h.apply i j))

theorem w001432 (τ : w541248 g) (z : Fin g → ℂ) (w : ℂ) : sym (w384715 τ z w) = of fun i j =>
    Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i :=
  w809892 (IsSymm.ext fun i j => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact w437025 _ _ _)

theorem w620623 : w496632 := by
  intro g τ z w α
  have e : sym (w384715 τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (w384715 τ z w) i.castSucc (Fin.last g) = z i ∧
      sym (w384715 τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (w384715 τ z w) i.castSucc j.castSucc = sym τ i j := by
    simp only [w001432, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, implies_true, and_self]
  refine ⟨e, ?_⟩
  rintro ⟨-, s2, ν, d, a1, a2, a3, w560602, w531508, w142267, a7⟩ h1 h2 h3 h4 h5
  have u : w055914 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have w253539 : ∀ i j, (sym τ i j).im = w639108 ν d i j := fun i j => (congrFun₂ a7 i j).trans (w587114 ν d i j)
  have w223984 : (sym τ).map im = of (w639108 ν d) := Matrix.ext w253539
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  have w747348 : ∀ i, |α i| ≤ 1 := fun i => by nlinarith [h3 i, abs_nonneg (α i)]
  have q : α ⬝ᵥ of (w639108 ν d) *ᵥ α ≤ ∑ i, ∑ j, |w580876 τ i j| := by
    simp only [dotProduct, mulVec, of_apply, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, w580876, w253539]
    exact (mul_le_of_le_one_left (by positivity) (w747348 i)).trans (mul_le_of_le_one_right (abs_nonneg _) (w747348 j))
  have S0 : 0 ≤ ∑ i, ∑ j, |w580876 τ i j| := by positivity
  have w750049 : ∀ i, d i ≤ ∑ i, ∑ j, |w580876 τ i j| := fun i => (w822058 u w560602 i).trans ((w253539 i i).ge.trans ((le_abs_self _).trans
    ((single_le_sum (f := fun j => |w580876 τ i j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun i => ∑ j, |w580876 τ i j|) (fun _ _ => by positivity) (mem_univ i)))))
  have c : ∀ i, (z i).im = ∑ k, d k * ν k i * ∑ j, ν k j * α j := fun i => by
    rw [show (z i).im = _ from congrFun h4 i, w223984]
    simp only [mulVec, dotProduct, of_apply, w639108, sum_mul, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _)
  replace q := (v489398 (ν := ν) (d := d) α).ge.trans q
  refine ⟨IsSymm.ext fun i j => w437025 _ _ _, fun i j => ?_,
    of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i => Fin.lastCases (∑ j, ν i j * α j) (ν i) j) i,
    fun i => Fin.lastCases (w.im - ∑ k, d k * (∑ j, ν k j * α j) ^ 2) d i, fun i => ?_, fun i j l => ?_, fun i j l => ?_,
    fun i => ?_, fun i j l => ?_, fun i l => ?_, Matrix.ext fun i j => ?_⟩
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only [e.1, e.2]
    exacts [h2, h1 _, h1 _, s2 _ _]
  · induction i using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, a1]
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [absurd l (lt_irrefl _), absurd l (Fin.le_last _).not_gt, a2 _ _ l]
  · induction i using Fin.lastCases with
    | last => exact absurd l (Fin.le_last _).not_gt
    | cast i =>
    induction j using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine (w471840 univ (η := 3 / 4 / (g + 1)) (by positivity) fun k _ => (abs_mul _ _).trans_le
        ((mul_le_of_le_one_left (abs_nonneg _) (u.le _ _)).trans ((le_div_iff₀' (by positivity)).2 (h3 k)))).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    · exact a3 _ _ l
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, w560602 _]
  · induction i using Fin.lastCases with
    | last => exact absurd j.2 (by rw [← l, Fin.val_last]; exact lt_irrefl _)
    | cast i =>
    induction j using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith [w750049 i], w531508 _ _ l]
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, w142267 _ l]
  · refine (map_apply ..).trans (Eq.trans ?_ ((w587114 _ _ i j).trans (Fin.sum_univ_castSucc _)).symm)
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [e.1, e.2, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, mul_zero, zero_mul, add_zero]
    · simp only [sq, mul_assoc, add_sub_cancel]
    · exact (c _).trans (sum_congr rfl fun _ _ => mul_right_comm _ _ _)
    · exact c _
    · exact w253539 _ _

end w056784.C.w496632

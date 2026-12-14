module

public import P.M95814
public import P.M52169

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace w243448

theorem w067744 {m : ℕ} (hm : 0 < m) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hτ2 : τ.im ≤ 2) :
    ∑ x ∈ w579006 m, w884590 (w476284 x τ) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) := by
  classical
  have key : ∀ x ∈ w579006 m, ∃ w : ℤ × ℤ, w ≠ 0 ∧
      w884590 (w476284 x τ) * ‖(w.1 : ℂ) * (x.1 * τ + x.2.1) + w.2 * x.2.2‖ ^ 2 =
        m * τ.im := by
    intro x hx
    obtain ⟨c, e, hce, h⟩ := w317876 hx τ
    exact ⟨(c, e), hce, h⟩
  choose! w hw0 hw using key
  have hpos : (0 : ℝ) < m * τ.im := mul_pos (by exact_mod_cast hm) τ.im_pos
  calc ∑ x ∈ w579006 m, w884590 (w476284 x τ)
      = ∑ x ∈ w579006 m,
          m * τ.im / ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have w713276 : ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 ≠ 0 := by
          intro h0
          have := hw x hx
          rw [h0, mul_zero] at this
          exact hpos.ne' this.symm
        rw [eq_div_iff w713276, hw x hx]
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        w011317 hm hτ hτ2 w hw0

end w243448

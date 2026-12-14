import P.M12966

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893

namespace w597423

theorem w659716 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : v174850 dep) :
    ∑ l, w731930 p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem w445574 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : v174850 fun _ : ι => m + 1) : v957260 p 1 b = ((∑ l, w731930 p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [w659716]
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end w597423

theorem w016134 : w597423 := by
  intro p _ m K ι _ _ _ P d h
  rw [w271546, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show v957260 p 1 b ≤ d
  rw [w597423.w445574, div_le_iff₀ hp]
  exact_mod_cast h b hb

end w439130.w078010

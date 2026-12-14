import Mathlib.Algebra.Module.StablyFree.Basic
import P.M79665
import P.M27302

section

open w403962 w403962.v724242 w403962.v050459
namespace w595962

open Matrix Submodule

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem w637148 {w : ι → F} :
    w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h =>
    by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

end

end w595962

end

section

open w403962.v724242
namespace w595962

theorem w807485.w563291 {K : w158202} {x : w965667} {A B : w440208 K}
    (h : w807485 x A) (k : w807485 x B) :
    w926949 A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact w297701 c c' (fun y => (h y).trans (k y).symm) z z'

end w595962

end

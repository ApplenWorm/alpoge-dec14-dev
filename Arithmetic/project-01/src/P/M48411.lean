import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M06476
import P.M82723

namespace w309431.Y

open w217432 v790910 Matrix Complex ComplexConjugate
variable {m n M M' κ κ' : ℕ} {σ : RingAut ℂ}
section
open Filter Topology

theorem w758258 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : AddSubgroup V}
    (hc : IsClosed (S : Set V)) {g : ℕ → V} (hg : ∀ n, g n ∈ S) {r : ℕ → ℝ} (w575353 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) {w : V} (hw : Tendsto (fun n => (r n)⁻¹ • g n) atTop (𝓝 w))
    (s : ℝ) : s • w ∈ S := by
  have t : Tendsto (fun n => (⌊s / r n⌋ : ℝ) * r n) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => s - r n) (h := fun _ => s)
      (by simpa using hr.const_sub s) tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := (div_lt_iff₀ (w575353 n)).1 (Int.lt_floor_add_one (s / r n))
      simp only
      linarith
    · exact (le_div_iff₀ (w575353 n)).1 (Int.floor_le _)
  refine hc.mem_of_tendsto (t.smul hw) (Eventually.of_forall fun n => ?_)
  rw [smul_smul, mul_inv_cancel_right₀ (w575353 n).ne', Int.cast_smul_eq_zsmul]
  exact S.zsmul_mem (hg n) _

end

end w309431.Y

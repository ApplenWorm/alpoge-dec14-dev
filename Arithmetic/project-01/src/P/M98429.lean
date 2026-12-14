import P.M18148
import P.M26259

set_option autoImplicit false

theorem w675311.w412927 : w675311.v119115 → w675311.w005902 → w675311.w568348 → w675311.w934338 → w675311.w158179 → w675311.w750543 := by
  intro _ _ ha fn w302158 k L _ _ _ _ B _ fg σ _ _ D m g hD hg
  refine w675311.w653546.w499379 B fg (fn k L B fg) g fun _ _ _ => ha (integralClosure B L) L g fun O w269440 h => ?_
  obtain ⟨u, h1, h2⟩ := hg O ⟨w269440, (w675311.w653546.v807956 B 0 (fun _ _ => isIntegral_zero) O h).1⟩
  have j : w740347.w196953.J.w707046 D u ∈ O := by
    rw [w740347.w196953.J.w707046, Matrix.det_apply']
    exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ =>
      (w675311.w653546.v807956 B (D (τ i)) (w302158 k L B fg _ (hD _)) O h).2 _ (h1 i))
  rw [one_mul] at h2
  exact (O.valuation_le_one_iff g).1 (h2.trans (pow_le_one' ((O.valuation_le_one_iff _).2 j) m))

import P.M20203
import P.M49711
import P.M32220

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w006736 : w729607 := by
  intro G L Ω F _ _ _ _ _ _ t hB X b
  refine ⟨fun w z h => ?_, fun S V hV i => ?_⟩
  · have hz : X.D z ≠ 0 := by
      obtain ⟨D, hD⟩ := G.w482450.w348956 Ω F z fun e he => by
        have := (h e).2
        rw [he, sub_self, map_zero] at this
        exact absurd (this ▸ le_max_left _ _) (by simp)
      intro h0
      rw [G.w482450.w302471 Ω F X.D D X.x X.hD] at hD
      simp [h0] at hD
    refine ⟨hz, fun f => ?_⟩
    rw [div_eq_inv_mul]
    exact (G.w290733 L Ω F t hB b w z h).2.1 (((X.D z)⁻¹ • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hz]) f
  · have w364845 : ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → w549286 b.1 (V.v i) f := by
      intro f hf hn c
      refine ⟨hV.ext i c, ?_⟩
      rcases le_or_gt (b.1 c) 1 with hc | hc
      · obtain ⟨l, hl⟩ := (G.w246212.mean L Ω t hB).residue b c hc
        have hc' : V.v i (algebraMap Ω F c) ≤ 1 := by rwa [hV.ext]
        rw [max_eq_left hc, hV.w978195 (hV.w719955 hf hc'), hV.w286203 hf hc',
          hV.w692426 (b.v179990 l) hl]
        exact sub_ne_zero.2 (hn l)
      · rw [max_eq_right hc.le, Valuation.map_sub_eq_of_lt_right, hV.ext]
        rw [hV.ext]
        exact hf.trans_lt hc
    have first := w364845 _ (hV.frame i).1 fun c h => by
      have := (S.X i).hD
      rw [← (hV.frame i).2, h] at this
      simp at this
    exact ⟨first, (G.w290733 L Ω F t hB b _ _ first).1, w364845⟩

end w439130.w902588.v349236

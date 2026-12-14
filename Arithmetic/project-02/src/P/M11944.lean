import P.M64888
import P.M23550

noncomputable section

namespace w439130.w618655

open w893729 w893729.v999155 w893729.v999155.w386538
open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w173494 : w801283 := by
  intro T
  refine ⟨fun g => ⌈(2 * g - 2 : ℝ) * (4 * ((2 * 2 - 1) * (g - 1)) + 5 : ℕ)⌉₊, by fun_prop, fun g => ?_⟩
  have hA := Loc.w363232.w645586 T g
  obtain ⟨A, eA⟩ : ∃ A, A = (2 * g - 2 : ℝ) * (4 * dim g 2 + 5 : ℕ) := ⟨_, rfl⟩
  dsimp only
  rw [← eA] at hA ⊢
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, w977972, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.w458584 κ.v654092
    κ.w078998 κ.w228776 hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, w977972, h4.trans ?_⟩
  rw [v190655.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

end w439130.w618655

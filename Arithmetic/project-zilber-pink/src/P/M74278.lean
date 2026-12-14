module

public import P.M33961
public import P.M90576
import P.M16939

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}

omit [Infinite K] in
theorem w737912 (G : w067741 M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (c₁ : ∀ i, IsCompl (P i) (G.v269580 i))
    (c₂ : ∀ i, IsCompl (P i) (G.v494659 (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).v945542 (G.v688623 (w615494 K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).v945542 (G.v688623 (w615494 K 1 1 n)) ≤ P (j - n)) :
    ∃ S : w968921 M, S.tow067741 = G ∧ (∀ i, (G.v494659 i).v945542 (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, v149832 (P i) (G.v269580 i) T) →
        (∀ i, v149832 (P i) (G.v494659 (-i)) T) → S.v240138 T := by
  have hl : ∀ i, G.v952861.v269580 i = G.v494659 (-i) := w264258.w316146 G
  obtain ⟨U, u, hu⟩ := w264258.w214202 G anti c₁ k₁
  obtain ⟨V, v, w573381⟩ := w264258.w214202 G.v952861 anti (fun i => hl i ▸ c₂ i) fun n j => by
    rw [w264258.w498013]; convert k₂ n j using 4; simp only [w615494]; ring_nf
  refine ⟨⟨G, U, V, u, v, hu.zero, w573381.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_,
    fun β i j h => ?_, hu.add, w573381.add, fun i => by rw [hu.flag, ← G.w367837, w573381.flag]⟩, rfl, hu.flag,
    fun T hπ h₁ h₂ => ⟨hπ, fun l => ⟨hu.w006465 T hπ h₁ l, w573381.w006465 T (fun _ => hπ _) (hl · ▸ h₂ _) l⟩⟩⟩
  · have := w573381.deg (-i - l - 1) l; dsimp only [w067741.v952861] at this; ring_nf at this ⊢; exact this
  · have := w573381.low β (-i - l - 1) l; dsimp only [w067741.v952861] at this; ring_nf at this ⊢; exact this
  · have := w573381.up β (-i - 1) (-j - 1) (by omega); dsimp only [w067741.v952861] at this; ring_nf at this
    exact this

end w357961.w080701

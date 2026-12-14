module

public import P.M26359
public import P.M92354
public import P.M67264

@[expose] public section

namespace w387988

open scoped MatrixGroups

theorem w995634 (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))) :
    (∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) ∨
    (¬ p ∣ Nat.card G ∧ (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60) ∨
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  by_cases hp : p ∣ Nat.card G
  · rcases w844172 G hp with w573381 | w862524
    · exact Or.inr (Or.inr (w433345 w573381))
    · exact Or.inl w862524
  · rcases w092948 p G hp with ⟨J, w513829, w557112, hcomm⟩ | ⟨hidx, -⟩
    · refine Or.inr (Or.inr ⟨J, fun h => w557112 (by simp [h]), w513829, fun g hg => ?_⟩)
      rcases hcomm g hg with h | h
      · exact ⟨1, by rw [one_smul]; exact h⟩
      · exact ⟨-1, by rw [neg_one_smul]; exact h⟩
    · refine Or.inr (Or.inl ⟨hp, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      omega

end w387988

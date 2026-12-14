import P.M42243

namespace w439130.v861911.v633830

namespace w704046

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

noncomputable def empty (β : τ → Bool) (x : τ → F) (n : ℕ) : v750023 β x n where
  D := ∅
  R := 0
  small := fun _ h => absurd h (Finset.notMem_empty _)
  zero := fun _ h => absurd h (Finset.notMem_empty _)
  jacobian := by
    have : IsEmpty (∅ : Finset τ) := ⟨fun i => Finset.notMem_empty _ i.2⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  base := fun _ h => absurd h (Finset.notMem_empty _)

end w704046

theorem w451958 : w704046 := by
  intro τ F _ _ _ β x e U
  classical
  let P : ℕ → Prop := fun j => ∃ S : v750023 β x (w892801 e U j), S.D.card = j
  have hP0 : P 0 := ⟨w704046.empty β x _, rfl⟩
  have hbound : ∀ j, P j → j ≤ Fintype.card τ := by
    rintro j ⟨S, hS⟩
    exact hS ▸ Finset.card_le_univ S.D
  obtain ⟨S, hS⟩ : P (Nat.findGreatest P (Fintype.card τ)) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨_, S, hS, fun S' hS' => ?_⟩
  have hmem : P (Nat.findGreatest P (Fintype.card τ) + 1) := ⟨S', hS'⟩
  have hle := hbound _ hmem
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle hmem

end w439130.v861911.v633830

import P.M85305
import P.M36480
import P.M22519

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208

theorem w830226 : w377635 := by
  intro c pl gp ge w510753 w293545 ex F K _ _ _ _ g D j hg hj
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', hE⟩ := ex F K g D j hj
  replace hE : D.w011663 j Φ τ j' := hE
  have := (w510753 F K g D).1
  obtain ⟨h1, h2, -⟩ := gp F K g j D.w236986.1 hj.1
  obtain ⟨w860464, h2', -⟩ := gp _ _ g j' D.w236986.2 hj'
  have hA := w088375 hΦ h1
  obtain ⟨C, hC, -, e⟩ := (c.w930249.w811665 F g _).1 hA.1 hA.2
  have off : ∀ y ∈ C.ring, ∃ f, w096939 j f ∧ y = Φ (j f) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := e ▸ hy
    obtain ⟨f, hf, rfl⟩ := ((pl F K g j D.w236986.1 hj.1).1 x).1 hx
    exact ⟨f, hf, rfl⟩
  obtain ⟨C₀, h₀, e₀, -⟩ := c.model D.O F g C hg hC
    (fun d hd => e ▸ hE.w153105 c pl gp w510753 w293545 hΦ hτ hj.1 hj' hd.1) fun h _ => by
      obtain ⟨f, hf, e⟩ := off _ (Algebra.subset_adjoin ⟨h, rfl⟩)
      exact e ▸ hE.w317189 w510753 hf
  refine ⟨C₀, μ, Φ, h₀, w214141 (F := F) c ge τ hτ C₀ h₀ ?_ ?_, hΦ, (e₀.trans e).symm⟩
  · rw [e₀, e]
    exact IsIntegrallyClosed.of_equiv (Φ.subalgebraMap (w801563 j)).toRingEquiv
  · have w573381 := ((c.w930249.w814691 _ g C₀ h₀).2.2.2.2.2.1 _ τ).1
    have hB := (c.w930249.w811665 D.κ g _).2 _ w573381 rfl
    rwa [w075967 (A := (C₀.map τ).ring) (Algebra.adjoin_le ?_) ⟨hB.1, hB.2.1⟩ w860464]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf, e⟩ := off _ (e₀.le (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact hE.v797687 w510753 hτ hf e

end w439130.w705092.Field

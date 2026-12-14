module

public import P.M46431

@[expose] public section

noncomputable section

namespace w439130.w611278

open w960567

theorem w305718 : w010445 := by
  intro w635249 g M w484989 hb hc τ z₀ hτ hz ε hε
  obtain ⟨K, hK, hKs, O, hO, w458523⟩ := hb τ z₀ hτ hz
  have hcc := hc τ z₀ hτ hz
  let W : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) :=
    {p | ∀ᶠ q in nhds p, w137641 q.1 →
      ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), w137641 τ'' ∧
        w011706 M τ'' z' s' r' = w011706 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
        ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε}
  have w909655 : IsOpen W := isOpen_setOfPred_eventually_nhds
  have w102701 : IsCompact ((fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W)) :=
    (hK.diff w909655).image_of_continuousOn ((w635249 g M).mono fun p hp => hKs p hp.1)
  have hp0 : w200916 M τ z₀ ∉ (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W) := by
    rintro ⟨p, ⟨w859421, hpW⟩, hfp⟩
    exact hpW (hcc p (hKs p w859421) hfp ε hε)
  refine ⟨O ∩ _, Filter.inter_mem hO (w102701.isClosed.isOpen_compl.mem_nhds hp0), ?_⟩
  rintro τ' z s r hτ' ⟨w538510, hxW⟩
  obtain ⟨p, w859421, hfp⟩ := w458523 τ' z s r hτ' w538510
  have hpW : p ∈ W := by
    by_contra h
    exact hxW ⟨p, ⟨w859421, h⟩, hfp⟩
  obtain ⟨τ'', z', s', r', h₁, h₂, h₃⟩ := Filter.Eventually.self_of_nhds hpW (hKs p w859421)
  exact ⟨τ'', z', s', r', h₁, h₂.trans hfp, h₃⟩

end w439130.w611278

import P.M89658
import P.M65696

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (w544844 v987712)
open w439130.E (v936915 w932892 w060389)
open w357961 w357961.w075803

private theorem w365919 {σ : Type} [Fintype σ] (Z : σ → v936915) : w932892 Z Z 0 := by
  simp [w932892, w080701.v780494]

private theorem w076069 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → v936915)
    (w512847 : ∀ α, w080701.Loc (Z α)) (β : τ) : w080701.Loc (v987712 φ Z β) :=
  (w080701.Loc.v361912 w512847).comp fun v => φ v β

theorem w270752 : w059252 := by
  intro X _ _ _ σ _ Z pt w512847
  obtain ⟨-, -, -, -, w419093, -, -, -, -, w970287, hComp, -, -, -, -, -, -, -, -, -, -, -, -, w607907, w851231,
    -, -, -, -, -⟩ := E.w816080.w763812.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact w365919 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : w932892 (w060389 g (w060389 g' Z)) (w060389 g (v987712 φ' Z)) p' :=
        w970287 _ _ _ g (fun α => (w512847 α).w205776 g') (w076069 φ' Z w512847) hg'
      have h2 : w932892 (v987712 φ' (w060389 g Z)) (v987712 φ' (v987712 φ Z)) p :=
        w419093 (w060389 g Z) (v987712 φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact w851231 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ w189535 ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • w189535) w189535 ≤ dist (g • w189535) (g • pt) + (dist (g • pt) pt + dist pt w189535) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist w189535 pt + (dist (g • pt) pt + dist pt w189535) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt w189535 := by rw [dist_comm w189535 pt]; linarith

end w439130.w906888.w682013.v992012

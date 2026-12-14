module
public import P.M42479

@[expose] public section

noncomputable section
open MeasureTheory
namespace w920300.w541013.w200861
open w357961 w357961.w080701

theorem w009327 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] [Nonempty Θ] (Z : w131897 → Γ) (w512847 : w369767 Z) :
    ∃ W : w131897 → Θ, w369767 (fun ω => (Z ω, W ω)) := by
  obtain ⟨W, hW, hI⟩ := w920300.v476373.w161858 (σ := Unit) (Γ := fun _ => Γ) (fun _ => Z)
    (fun _ => w512847.1) Θ
  refine ⟨W, w250976.mpr ⟨w512847, hW, w512847.1, hW.1, fun c z => ?_⟩⟩
  have h := hI.2.2 (fun _ => c) z
  simp only [funext_iff, forall_const] at h
  exact h

end w920300.w541013.w200861

end

module
public import P.M08298
public import P.M68071
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w856758

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem w461069 {Θ w223361 : Type} [Fintype Θ] [Fintype w223361] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → w223361)
    (b : w223361 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (w062687 ρ φ (v665726 : w889322 w Γ)) (w062687 ρ ψ (v665726 : w889322 w Δ)) 0 := by
  refine ⟨hact, fun A X w611673 => ?_⟩
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hact d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hact d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  have w671918 : w369767 (v908891 (fun o => act (A o) (X o)) X) :=
    w369767.comp w611673 (w546029 (Equiv.ofBijective _ hg))
  have hI : Indep A X := (w250976.1 w611673).2.2
  have hI' : Indep (fun o => act (A o) (X o)) X := (w250976.1 w671918).2.2
  have w513829 : Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    hI.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hJ' : Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    hI'.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hC : w851296 w.A.tow058570 (v908891 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) =
      w851296 w.A.tow058570 (v908891 (fun o => φ (A o)) (fun o => ψ (X o))) := by
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [v908891, hφ, h1, h2]
    · simp only [v908891, Prod.mk.injEq, hφ] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact ⟨hb _ h1, h2⟩
  have key : w851296 w.A.tow058570 (fun o => φ (act (A o) (X o))) ⊞₂ w851296 w.A.tow058570 (fun o => ψ (X o)) =
      w851296 w.A.tow058570 (fun o => φ (A o)) ⊞₂ w851296 w.A.tow058570 (fun o => ψ (X o)) := by
    rw [← (w878789 w513829).1, ← (w878789 hJ').1, hC]
  simp only [w062687, v665726, w903466.w305512]
  rw [← w903466.w658576, ← w903466.w658576, key, dist_self]

end w920300.v477383.w856758

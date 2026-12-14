module

public import P.M65327
public import P.M08298
public import P.M10520
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w418820

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w651718 {Γ₁ Γ₂ Θ : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Θ] {act : Γ₂ → Θ → Γ₂}
    (L : w889322 w Γ₁) {R : w889322 w Γ₂} {y : w889322 w Θ} {β : ℝ} (h : Le act R y β) :
    Le (fun p c => (p.1, act p.2 c)) (w889322.box L R) y β := by
  have hb : ∀ c, Function.Bijective fun p : Γ₁ × Γ₂ => (p.1, act p.2 c) := fun c =>
    Function.Bijective.prodMap Function.bijective_id (h.1 c)
  have h0 : Le (fun p c => (p.1, act p.2 c)) (v663963 Prod.fst (w668252 (Φ := Γ₂)) L) (v665726 : w889322 w Θ) 0 := by
    refine ⟨hb, fun A X _ => ?_⟩
    simp [v663963, w889322.v663963, v665726]
  have h1 : Le (fun p c => (p.1, act p.2 c)) (v663963 Prod.snd (w650351 (Φ := Γ₁)) R) y β := by
    refine ⟨hb, fun A X w611673 => ?_⟩
    have hu : w369767 fun o => ((A o).2, X o) :=
      w723595 (w650351 (Φ := Γ₁)) _
        (w723595 (v477383.w546029 (Equiv.prodAssoc Γ₁ Γ₂ Θ)) _ w611673)
    exact h.2 (fun o => (A o).2) X hu
  have h2 := w958393 (v637389 h0 h1) (y' := y) (e := 0) (fun X _ => by simp [add, w889322.w883630, v665726])
  exact w879698 h2 (by simp)

end w920300.v468098.w418820

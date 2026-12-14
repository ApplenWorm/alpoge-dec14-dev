module

public import P.M65327
public import P.M44888
public import P.M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v477383

variable {w : w883580.w178017} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem w045219 {Γ : σ → Type} [∀ α, Fintype (Γ α)] (d : σ' ≃ σ) (F : ∀ α, w889322 w (Γ α))
    (Z : w131897 → ∀ α, Γ α) (w512847 : w369767 Z) :
    (w889322.v361912 F).Y Z = (w889322.v361912 fun a => F (d a)).Y fun o a => Z o (d a) := by
  obtain ⟨hU, hI⟩ := (w834876 (E := fun α o => Z o α)).mp w512847
  obtain ⟨K, hK, hmem, -⟩ := w525773 hI (x := fun α => (F α).Y fun o => Z o α)
    fun α => ⟨w755866 w.A.prod ((F α).mean _ (hU α)), (F α).fix _ (hU α)⟩
  show w381257 Finset.univ (fun α => (F α).Y fun o => Z o α) =
    w381257 Finset.univ fun a => (F (d a)).Y fun o => Z o (d a)
  have h := w870219 hK (fun α => (F α).Y fun o => Z o α) hmem d Finset.univ
    fun i _ j _ hij => d.injective hij
  rw [Finset.image_univ_of_surjective d.surjective] at h
  exact h.symm

end w920300.v468098.w784141

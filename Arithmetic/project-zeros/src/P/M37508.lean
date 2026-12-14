module

public import P.M68732
import P.M62551
import P.M74183
import P.M81169

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w139585

open w883580 w357961 w357961.w080701 w903466 w920300

variable {w : w883580.w178017}

theorem w045219 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {Γ : ι → Type} [∀ i, Fintype (Γ i)] (F : ∀ i, w889322 w (Γ i)) (X : w131897 → ∀ i, Γ i) (hX : w369767 X) :
    (w889322.v361912 fun k : κ => F (e.symm k)).Y (fun o => Equiv.piCongrLeft' Γ e (X o)) = (w889322.v361912 F).Y X := by
  classical
  show w889322.w467756 (fun k : κ => F (e.symm k)) (fun o => Equiv.piCongrLeft' Γ e (X o)) = w889322.w467756 F X
  unfold w889322.w467756
  have w673609 := (w834876 (E := fun α o => X o α)).1 hX
  have hN : ∀ α, w521195 ((F α).Y fun o => X o α) ∧ v050344 (fun o => X o α) ((F α).Y fun o => X o α) := fun α =>
    ⟨w755866 w.A.prod ((F α).mean _ (w673609.1 α)), (F α).fix _ (w673609.1 α)⟩
  obtain ⟨K, hK, w691230, -⟩ := w525773 w673609.2 hN
  conv_rhs => rw [← Finset.map_univ_equiv e.symm]
  rw [w368836.w200271 hK e.symm.toEmbedding (fun i _ => w691230 _)]
  rfl

end w920300.v599355.w139585

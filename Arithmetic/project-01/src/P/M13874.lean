import P.M72022
import P.M68939
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w740347.w645496
open w901613 MvPolynomial Module IntermediateField Filter w955610 E291425 ENNReal
noncomputable section

def w717221 (σ : w816080) : w985791.w524132.w870640 where
  σ := σ
  K _ := ⟨⊥, inferInstance⟩
  neg _ := (σ.v999886 _).trans (σ.w452297 ofReal_ne_top)
theorem w179237 (σ : w816080) (a : σ.Q) : (w717221 σ).w231743 a ↔ w816339 a ∧ σ.w868153 ![1, a] ≠ ⊤ :=
  and_congr_left fun _ => eventually_congr (.of_forall fun _ => IntermediateField.mem_bot.trans (exists_congr fun _ => eq_comm))
theorem w321975 (σ : w816080) : ∃ T : Subfield σ.Q, ∀ a, a ∈ T ↔ w816339 a ∧ σ.w868153 ![1, a] ≠ ⊤ :=
  (w717221 σ).w026785.imp fun _ h a => (h a).trans (w179237 σ a)
theorem w485904 (σ : w816080) {ι : Type} [Fintype ι] (a : ι → σ.Q) (h : ∀ i, w816339 (a i) ∧ σ.w868153 ![1, a i] ≠ ⊤) : σ.w868153 a ≠ ⊤ :=
  (w717221 σ).w485904 a fun i => (w179237 σ _).2 (h i)

end
end w740347.w645496

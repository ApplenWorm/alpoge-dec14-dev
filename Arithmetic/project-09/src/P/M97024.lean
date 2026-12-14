module

public import P.M36468
import P.M76314

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem w530866 {𝓛 : w412838} {x : ℕ} (P : v853187 𝓛 x) (hψ : 𝓛.w473265) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.w102026 → F) → w654877)
    (w : v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w342685) → w689164 (𝓛.l + 1)) :
    ∑ κ, v777704 (P.good κ) * (P.w758493 κ).val E w =
      P.v489398 (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.v382616 (w174206 E) z * v777704 (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [v853187.v489398, v532100, @w237577 Val.v509967]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← w308973.w713389 (P.ok κ h) (w308973.w687120 (P.ok κ h) hψ hb) E κ, w147641 h, one_mul]
    simp only [Sum.elim_inl, w147641 h, one_mul]
  · simp only [Sum.elim_inl, w689352 h, zero_mul, sum_const_zero]

end
end w357961.v810778

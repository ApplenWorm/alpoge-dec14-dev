module

public import P.M89301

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

open v900361

theorem v211985 (h₁ : w499401) (h₂ : w159696) : False := by
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := v538031 h₁ h₂
  obtain ⟨cp, hp⟩ := w087509
  obtain ⟨e', w734877, par⟩ := w284305 ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, w040329, w915672, w905775, xC, W⟩ := v092244 e'
  have w421463 : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) w734877).trans w040329
  obtain ⟨C₁, w456816⟩ := w717044 c2 w421463 w905775 xC w915672 W
  obtain ⟨C₂, X⟩ := w425586 (c2.trans ((Nat.le_self_pow (by omega) c).trans w421463)) w456816
  obtain ⟨C₃, Y⟩ := v879284 (by omega) c2 w040329 w905775 xC w915672 W w456816
  obtain ⟨n₁, β, K', K0, q⟩ := w270791 h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.w838305 h.w862646
  obtain ⟨ε⟩ := w683829 P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.w392597 h.l1 P.H.succ_pos h.w568345 h.w180261 h.w079641
    (le_trans (by omega) h.w166225) h.w285968 h.w924829
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.w816339 × Bool ⊕ Fin P.w342685)
    (β := v188849 P.T) (by simpa [add_assoc] using h.w166225)
  have c0 : card Val.v509967.w229600 = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@w107230 Val.v509967) = 6561 := by rw [w806200, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, w269817, v6, w623771⟩ := L Val.v509967 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.w767558 P.no (a * P.I₁ + 1) P.γ₁ P.w393528
    Val.w081284 h.w802905 h.w538570 h.w179563 h.w413218 h.w225275 h.w939991 h.w520180 h.w648305 h.w792949 h.w344252 le_rfl (cf ▸ h.w973144)
  have w593578 : card (P.w170518 ⟨a, e, K, n₀, cp⟩ ε ψ cn).v921748 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.w342685) := by simp
  refine w400053 (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.w605161)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(w618889 h.w109557 h.D1 _).trans (w269817 z).1, (w269817 z).2⟩) (fun f hf => ?_)
    fun j => v205952 h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3) (v6 P.q₁ h.w843415 (cf ▸ h.w955852) h.w430817 h.w116124) ε ψ cn j
  exact v523691 (𝓛 := P.w170518 ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.w196953 _, P.w741821, 1, 1, P.c₁, P.σ₁⟩)
    (w623771 P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.w464435))) h.w223984
      (w593578 ▸ h.w986534) rfl h.w982174 h.w780341 h.D1 rfl (w211561 h) h.w111038 h.w833510 (w593578 ▸ h.w743707)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.w747348 h.w583709 (by positivity) h.w462446 h.w568345 h.w744651 h.w180261
    h.w810668 h.w623347

end
end w357961.v810778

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
  obtain ⟨a, e, K, n₀, ha, he, hK, L⟩ := v538031 h₁ h₂
  obtain ⟨cp, w683248⟩ := w087509
  obtain ⟨e', w681963, hP⟩ := w284305 ⟨a, e, K, n₀, cp⟩ ha he hK
  obtain ⟨x, c, c₂, C, hc, hcx, hc₂, w607942, hxC, hW⟩ := v092244 e'
  have w376869 : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) w681963).trans hcx
  obtain ⟨C', hT⟩ := w717044 hc w376869 w607942 hxC hc₂ hW
  obtain ⟨C₂, hX⟩ := w425586 (hc.trans ((Nat.le_self_pow (by norm_num) c).trans w376869)) hT
  obtain ⟨C₃, hY⟩ := v879284 (by omega) hc hcx w607942 hxC hc₂ hW hT
  obtain ⟨w770535, β, w432737, w841292, hq⟩ := w270791 h₁ (x + 1)
  obtain ⟨P, h⟩ := hP ⟨e', x, C, C₂, C₃, w770535, β, w432737⟩ rfl w841292
  set k : w016332 := ⟨a, e, K, n₀, cp⟩
  obtain ⟨φ, hφ⟩ := hq P.C₀ P.C₀' P.n h.x1 h.w838305 h.w862646
  obtain ⟨ε⟩ := w683829 P.T' (P.l + 1)
  obtain ⟨ψ, hψ, hΘ⟩ := w683248 P.T (P.H + 1) P.π P.q P.b P.w392597 h.l1 (Nat.succ_pos _) h.w568345 h.w180261 h.w079641
    (le_trans (by omega) h.w166225) h.w285968 h.w924829
  obtain ⟨cn⟩ : Nonempty (Fin (P.H + 1) × Fin P.π ⊕ Fin P.w816339 × Bool ⊕ Fin P.w342685 ↪ v188849 P.T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm, Nat.add_assoc] using h.w166225)
  have h0 : card (@Val.w229600 Val.v509967) = 0 := Fintype.card_eq_zero_iff.2 ⟨nofun⟩
  have hfac : card (@w107230 Val.v509967) = 6561 := by rw [@w806200 Val.v509967, h0]; simp
  obtain ⟨V₁, E, v1, v2, v3, -, hE, w528673, hS⟩ := L Val.v509967 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.w767558 P.no
    (k.a * P.I₁ + 1) P.γ₁ P.w393528 nofun h.w802905 h.w538570 h.w179563 h.w413218 h.w225275 h.w939991 h.w520180 h.w648305 h.w792949 h.w344252 le_rfl
    (by rw [hfac]; exact h.w973144)
  have hPl : card (P.w170518 k ε ψ cn).v921748 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.w342685) := by simp
  refine w400053 (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.w605161)) (E := E) hψ
    (fun Kv _ => ?_) (fun z => ⟨(w618889 h.w109557 h.D1 _).trans (hE z).1, (hE z).2⟩) (fun f hf => ?_)
    fun j => v205952 h L hX hY w841292 hφ v1 v2 (by simpa [h0] using v3)
      (w528673 P.q₁ h.w843415 (by rw [hfac]; exact h.w955852) h.w430817 h.w116124) ε ψ cn j
  · obtain ⟨Θ, hR, hx⟩ := hΘ Kv
    exact ⟨Θ, by simpa [Nat.mul_assoc] using hR, hx⟩
  · have w217862 := hS P.T' P.T P.y P.n₁ P.σ₁ ε (P.w170518 k ε ψ cn).v921748 ⟨P.w196953 k, P.w741821, 1, 1, P.c₁, P.σ₁⟩
      (fun b => cond b (16 * k.a * 2 ^ (k.a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.w464435))) h.w223984
      (hPl ▸ h.w986534) rfl h.w982174 h.w780341 h.D1 rfl (w211561 h) h.w111038 h.w833510 (by rw [hPl]; exact h.w743707)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f hf
    exact v523691 w217862 le_rfl (by simp) h.w747348 h.w583709 (Nat.two_pow_pos _) h.w462446 h.w568345 h.w744651 h.w180261 h.w810668 h.w623347

end
end w357961.v810778

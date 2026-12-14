module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M93821
public import P.M01628
public import P.M10275

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w113893

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w920193 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
        ∃ (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (D : w131897 → Box Q₂) (a₂ : w.A.M.F),
          w369767 (fun o => (B' o, Z o, D o)) ∧ a₂.v463997 = 0 ∧
          v050344 (v908891 (fun o => D o + (fun α => ((B' o α).val : ZMod (Q₂ α)))) Z) a₂ ∧
          dist ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
              w851296 w.A.tow058570 D) (a₂ ⊞₂ w851296 w.A.tow058570 D) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cS, hN⟩ := w920300.v307400.w967668.w164263 hS c₁
  obtain ⟨w591178, hC⟩ := w920300.v307400.w319533 hS (max cS 1) (le_max_right _ _)
  refine ⟨max cS w591178, fun c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J u hu B' Z w182151 => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, w354342, w463900, w328243⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H w181343
  have hle : ∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro α
    have hpos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have w704251 : (Q α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (w181343.w328857 α)
    have w404670 : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.w487912]) c
    exact (mul_le_mul_of_nonneg_right w704251 w404670).trans (w354342 α)
  obtain ⟨D, hD, w793388⟩ := w264918 (Box Q₂) w182151.1
  have hP : w369767 (v908891 D (v908891 B' Z)) := w250976.2 ⟨hD, w182151, w793388⟩
  have hU : w369767 (fun o => (B' o, Z o, D o)) :=
    hP.comp (w546029 ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)))
  have w800729 := Indep.w381272 hD w793388
    (fun w007793 : Box Q × Box N => Equiv.addRight (fun α => ((w007793.1 α).val : ZMod (Q₂ α))))
  have hV : w369767 (v908891 (fun o => D o + fun α => ((B' o α).val : ZMod (Q₂ α))) Z) :=
    w250976.2 ⟨w800729.1, w063112.w949131 w182151,
      Indep.mono w800729.2 (w063112.w656511 _) (w063112.w733382 (v908891 B' Z) (fun w007793 : Box Q × Box N => w007793.2))⟩
  have hW : w369767 (fun o => w961946 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) :=
    hV.comp w876560
  refine ⟨Q₂, hQ₂, D, (w479061 e (fun α => (J₂ α).tow223076.tow889322) u).Y
    (fun o => w961946 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)), hU,
    (w479061 e (fun α => (J₂ α).tow223076.tow889322) u).mean _ hW, ?_, ?_⟩
  · exact v050344.mono ((w479061 e (fun α => (J₂ α).tow223076.tow889322) u).fix _ hW)
      (fun o o' h => congrArg (fun p : Box Q₂ × Box N => w961946 p.1 p.2) h)
  · exact hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H w181343 J u hu sc₂ Q₂ J₂
      hω hn hlo hY hT he hG₂ hτ (max cS 1) (le_max_left _ _) hR₂ hle w463900 w328243 B' Z D hU

end w920300.v307400.w113893

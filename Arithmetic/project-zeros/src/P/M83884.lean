module

public import P.M09839
public import P.M03453
public import P.M48571
public import P.M73801
public import P.M68287
public import P.M66027
public import P.M28661
public import P.M74183
public import P.M47207

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w137839

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w965420 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      ∃ u₀ : (w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F,
        Eqv u₀ ∧ ∀ E, w369767 E → w521195 (u₀ E) ∧ v050344 E (u₀ E) ∧
          dist (w045136 h η β r k₀ w sc.n i P E) (u₀ E) ≤ w648824.v670591 sc 1 := by
  obtain ⟨c₁, h₁⟩ := w636434.w966533
  obtain ⟨c₂, h₂⟩ := w197462.w074707
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w821411 w106278 P hP i
  obtain ⟨h7, L, B, N, ℓ, s, hn, hrp, w291209, hℓ, hB, w423081⟩ :=
    h₁ w821411 (w111917.mono (le_max_left _ _) w106278) P hP i
  have w032394 := h₂ w821411 (w111917.mono (le_max_right _ _) w106278) P hP
  haveI : (w.core P).W'.IsDense := (w.core P).dense
  obtain ⟨u, hu⟩ := w920300.w651662.w690941 (w.sys P h7) w.w012600 hn h7 hrp L w291209 ℓ hℓ hB s
  have hT := w920300.w651662.w889005 (w.sys P h7) w.w012600 hn h7 hrp L hB s u
  let w316332 : (Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
    Equiv.arrowCongr (Equiv.punitProd (Fin (w021946 β r + 1))) (Equiv.refl _)
  set t : ℝ≥0 := (((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ with ht
  refine ⟨fun E => t • w920300.w651662.w494603 (w.sys P h7) L B (fun o l => E o ((), l)) s u, ?_, fun E hE => ?_⟩
  · intro g E hE
    have h1 := Eqv.comp hT.2 (w080701.w546029 w316332) g E hE
    rw [smul_comm]
    exact congrArg (t • ·) h1
  · have w745764 : w369767 fun o l => E o ((), l) := w369767.comp hE (w080701.w546029 w316332)
    obtain ⟨hIn, w683842⟩ := hT.1 _ w745764
    have hF : v050344 E (w920300.w651662.w494603 (w.sys P h7) L B (fun o l => E o ((), l)) s u) :=
      v050344.mono w683842 fun ω ω' hω => by simp only [hω]
    refine ⟨hIn.smul t, fun g hg => ?_, ?_⟩
    · rw [smul_comm, hF g hg]
    · rw [w423081 E hE, w903466.v039638]
      have hd : dist (w920300.w651662.w474316 (w.sys P h7) L (w021946 β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s)
          (w920300.w651662.w494603 (w.sys P h7) L B (fun o l => E o ((), l)) s u) ≤
            Real.sqrt (w920300.w651662.w739605 (P : ℕ) (w021946 β r) sc.n) := by
        have h2 := hu _ w745764
        rw [w714229.w971349, w360789] at h2
        exact Real.le_sqrt_of_sq_le h2
      calc (t : ℝ) * dist _ _ ≤ t * Real.sqrt (w920300.w651662.w739605 (P : ℕ) (w021946 β r) sc.n) :=
            mul_le_mul_of_nonneg_left hd t.coe_nonneg
        _ ≤ w648824.v670591 sc 1 := w032394

end w920300.v468098.w137839

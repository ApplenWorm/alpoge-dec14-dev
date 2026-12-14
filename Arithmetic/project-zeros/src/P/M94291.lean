module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M93821
public import P.M01628
public import P.M03376
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w707129 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], w780015 c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.w514595 sc (Q' α) (st α),
          v477383.w623087 (w828377 e (fun α => (J α).tow223076.tow889322) u N)
            (w828377 e (fun α => (J' α).tow223076.tow889322) u N) (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cN, hN⟩ := w513157 hS c₁
  obtain ⟨w591178, hC⟩ := w319533 hS (cN + 1) (by omega)
  refine ⟨max cN w591178, fun c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J u hu Q' _ w177573 J' => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, w354342, w463900, w328243⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H w181343
  have hR₂' : w111917 cN sc₂ g := w883580.w111917.mono (by omega) hR₂
  have hle : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], w780015 c sc g e st m l L q₀ N P H →
      ∀ α, (P α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro P _ hP α
    have hpos : (0 : ℝ) < P α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P α))
    have w704251 : (P α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hP.w328857 α)
    have w404670 : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.w487912]) c
    exact (mul_le_mul_of_nonneg_right w704251 w404670).trans (w354342 α)
  have h1 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H w181343 J u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q w181343) w463900 w328243
  have h2 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q' H w177573 J' u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q' w177573) w463900 w328243
  intro X hX
  calc dist _ _ ≤ dist ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y X)
          ((w828377 e (fun α => (J₂ α).tow223076.tow889322) u N).Y X) +
        dist ((w828377 e (fun α => (J' α).tow223076.tow889322) u N).Y X)
          ((w828377 e (fun α => (J₂ α).tow223076.tow889322) u N).Y X) := dist_triangle_right _ _ _
    _ ≤ (sc.T ^ c₁)⁻¹ / 2 + (sc.T ^ c₁)⁻¹ / 2 := add_le_add (h1 X hX) (h2 X hX)
    _ = (sc.T ^ c₁)⁻¹ := by ring

end w920300.v307400.w761928

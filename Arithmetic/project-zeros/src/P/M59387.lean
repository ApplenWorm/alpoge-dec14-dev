module

public import P.M91130
public import P.M72078
public import P.M09247
public import P.M23067
public import P.M00916
public import P.M33598
public import P.M37621
public import P.M19419
public import P.M05341
public import P.M27595
public import P.M64967
public import P.M40163
public import P.M77915
public import P.M38589

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

def w724300 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (W : ℕ) [NeZero W] (y : w889322 w (∀ α, ZMod (q α))) : w889322 w (∀ α, ZMod (q α)) :=
  w889322.smul 5 (w792382 (1 / 5) (fun _ => W) y)

theorem v551651 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : w889322 w (w502244.Box fun _ : w536022 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      v542217 y R' D o → v974137 y S Λ e →
      w974681 sc (fun α : w536022 κ m => (w240087 η m α.2).w321324 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w144721 kl w202795 m α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322) e₁) →
      v542217 (w724300 W y) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) ∧
      v974137 (w724300 W y) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) ∧
      w974681 sc (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) (w724300 W y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
        (5 * δ + v670591 sc 9) ∧
      ∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 (w724300 W y) (w889322.v361912 fun α => (ζ α).tow889322) (5 * e₁ + 5 * e + v670591 sc 9) := by
  obtain ⟨a1, w456038⟩ := w919776.w240537 hH
  obtain ⟨a2, w475049⟩ := w919776.w752860 hH
  obtain ⟨a3, w303567⟩ := w919776.w967390 hH
  obtain ⟨w560602, w824431⟩ := w919776.w050165 hH
  refine ⟨max (max a1 a2) (max a3 w560602), fun ce hce => ?_⟩
  obtain ⟨C1, c1, t1⟩ := w456038 ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce)
  obtain ⟨w171972, c2, t2⟩ := w475049 ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨w534748, w915672, w823203⟩ := w303567 ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨w790561, w905775, w748634⟩ := w824431 ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C1 w171972) (max w534748 w790561), max (max c1 c2) (max w915672 w905775), ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ H W _ w556780 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    w890316 hMod w831980 w649543
  exact ⟨t1 _ _ ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl w202795 N R H W w556780 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ w890316 hMod w831980 w649543,
    t2 _ _ ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl w202795 N R H W w556780 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ w890316 hMod w831980 w649543,
    w823203 _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl w202795 N R H W w556780 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ w890316 hMod w831980 w649543,
    w748634 _ _ ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl w202795 N R H W w556780 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ w890316 hMod w831980 w649543⟩

end w920300.Base

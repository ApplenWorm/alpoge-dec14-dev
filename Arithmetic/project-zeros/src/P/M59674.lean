module

public import P.M93831
public import P.M68732
public import P.M57371
public import P.M62551

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w493791.w036542

open w883580 w357961 w357961.w080701 w903466 w920300

variable {w : w178017}

theorem w024786 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • w381257 s x = w381257 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact w903466.v171606 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [w903466.w658576, ih]

end w920300.w493791.w036542

namespace w920300.w493791

open w883580 w357961 w357961.w080701 w903466 w920300

variable {w : w178017} {sc : w816080} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' w856897 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]

theorem w240880 (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
    (hU : w369767 (fun ω k => (X₁ k ω, E k ω))) (ρ : ℝ≥0) :
    ρ • w.w091211 ch X₁ E = w381257 Finset.univ fun k : σ × Fin N =>
      if k.1 ∈ ch then ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else (0 : w.A.M.F) := by
  have w418712 : w380137 (fun k : σ × Fin N => v908891 (X₁ k) (E k)) :=
    (w834876 (E := fun k ω => (X₁ k ω, E k ω)).1 hU).2
  have hL : ∀ k, Loc (v908891 (X₁ k) (E k)) := w418712.1
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := w.A.tow058570) w418712
    (x := fun k => w851296 w.A.tow058570 (v908891 (X₁ k) (E k))) fun k => ⟨w386961 (hL k), w866599 (hL k)⟩
  unfold w178017.w091211
  rw [w036542.w024786,
    w206857.w482313 w209780 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => w209780.smul ρ _ (hmem k)]

end w920300.w493791

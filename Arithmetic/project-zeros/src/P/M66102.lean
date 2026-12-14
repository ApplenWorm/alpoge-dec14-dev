module

public import P.M00513
public import P.M48366
import P.M06836
import P.M36698
import P.M06617
import P.M51957

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w930723

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem w135593 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : w889322 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => w177996 Z (T γ)) (v493246 q' v ρ₀ Y) (w968287 ((r : ℝ≥0) + ρ₀) T) (w648824.v670591 sc 5) := by
  have hR : w917003.w429065 v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) := by
    exact ⟨Real.rpow_nonneg (le_trans (by positivity) w890153.1) _, w551665.w934709 w890153 v T hT hnm,
      w551665.w192078 w890153 v T hq hΓ⟩
  have w359813 := w917003.w731537 (w := w) (q' := q') v ρ₀ Y T (h := fun _ x => x)
    (g := fun i => w694338 v i) (fun _ _ => rfl) hR
  have w752278 := v477383.w958393 w359813 (w462039.w758211 (w := w) T r ρ₀)
  have hbij : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => w177996 Z (T γ) := by
    intro γ
    refine ⟨fun Z Z' h => ?_, fun Z => ⟨w177996 Z (-T γ), ?_⟩⟩
    · funext α
      have := congrFun h α
      simpa [w177996] using this
    · funext α
      simp [w177996]
  have w489992 := v477383.w432844 (w643525 := fun Z γ => w177996 Z (T γ)) hbij (fun _ _ => rfl) w752278
  have w032394 := w079330.w649446 w890153 hρ
  exact v477383.w879698 w489992 (by simpa using w032394)

end w920300.v173046.w930723

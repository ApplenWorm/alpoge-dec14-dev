module

public import P.M00513
public import P.M48366
public import P.M06836
public import P.M36698
public import P.M51957

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w659621

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem w624752 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : w889322 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => w177996 Z (T γ)) (v493246 q' v ρ₀ Y) (w573252 r v ρ₀ T) (w648824.v670591 sc 5) := by
  have hR : w917003.w429065 v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) :=
    ⟨Real.rpow_nonneg (le_trans (by positivity) w890153.1) _, w551665.w934709 w890153 v T hT hnm,
      w551665.w192078 w890153 v T hq hΓ⟩
  have h1 := w917003.w731537 (w := w) (q' := q') v ρ₀ Y T (fun i => w694338 v i) (fun _ x => x)
    (fun _ _ => rfl) hR
  have hN : w623087 (add (v193216.w774468.v113546 (fun i => v193216.w774468.w223211 1 fun γ => w694338 v i (T γ)) r)
      (v193216.w774468.w223211 ρ₀ T)) (w573252 (w := w) r v ρ₀ T) 0 := by
    have := w917003.w503970
      (w623087.add (w917003.w773520 (v193216.w774468.w654650 r v T))
        (w917003.w922032 (y := v193216.w774468.w223211 ρ₀ T) fun _ _ => rfl))
      (w917003.w922032 (y' := w573252 (w := w) r v ρ₀ T) fun X _ => by
        simp only [add, w889322.w883630, v193216.w774468.w885705]
        rfl)
    simpa using this
  have h0 : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => w177996 Z (T γ) := fun γ => by
    rw [← Finite.injective_iff_bijective]
    intro Z₁ Z₂ h
    funext α
    have := congrFun h α
    simpa [w177996] using this
  have h3 := w432844 (w643525 := fun Z γ => w177996 Z (T γ)) h0 (fun _ _ => rfl) (w958393 h1 hN)
  refine w879698 h3 ?_
  have := w079330.w649446 w890153 hρ
  linarith

end w920300.v173046.w659621

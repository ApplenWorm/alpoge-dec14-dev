import P.M08444

noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w093005 w451514 w183838 v931748 w049056 w665140)

namespace w827254

theorem w232422 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → v129527 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end w827254

theorem w987423 : w827254 := by
  intro w127311 w825991 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' w917482 w225853
  have key : ∀ j ≤ s, ∀ F ∈ w793878 p n k ρ u g τ γ j,
      ev (w080701.w702044 p) (fun _ : ι => n) (fun l => m ^ w927159 n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, w532567⟩ := w127311 ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact w825991 ι s n k hn τ p (w665140 n k γ j) b hle m z' w917482
        (w225853 _ (w827254.w232422 p _ n (w093005 k) _ _ _ _ (by omega : j + 1 ≤ s) w532567))
  exact key s le_rfl

end w439130.w906888.w735106

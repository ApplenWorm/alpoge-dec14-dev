module
public import P.M24467
public import P.M52190
public import P.M27677
public import P.M21336

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w929451 : ∀ {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {p g g' top : σ → ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}, lam ≤ 1 → w648824.w841544 sc → sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, w883580.w849085 sc.n (p α) ∧ w883580.w849085 sc.n (g α) ∧ w883580.w849085 sc.n (g' α) ∧ w883580.w849085 sc.n (top α)) →
    (∀ α, w779923.w616240 (p α) ∧ w779923.w616240 (g α) ∧ w779923.w616240 (g' α) ∧ w779923.w616240 (top α)) →
    (∀ α j μ, g α j μ = 0 ∨ g α j μ = 1) → (∀ α j μ, g' α j μ = 0 ∨ g' α j μ = 1) →
    (∀ α j μ, top α j μ = 0 ∨ top α j μ = 1) →
    (∀ α j μ, g α j μ ≤ g' α j μ) → (∀ α j μ, p α j μ ≤ lam) → (∀ α j μ, g' α j μ ≠ 0 → p α j μ = lam) →
    (∀ α j μ, p α j μ + (1 - lam) * g' α j μ ≤ top α j μ) →
    (∀ α (a : ℕ → ℝ → ℝ≥0), w883580.w849085 sc.n a → w779923.w616240 a → (∀ j μ, a j μ ≤ top α j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.w514595 sc Q a)) ∧
      (∃ ζ : w551197 w sc (q α) a, w648824.w464626 ζ) ∧ (∃ ζ : w551197 w sc (q' α) a, w648824.w464626 ζ)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, Real.log (q α) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    ∀ (ζ₁ : ∀ α, w551197 w sc (q α) (p α + (1 - lam) • g' α)) (ζ₂ : ∀ α, w551197 w sc (q' α) (g α))
      (ζ : ∀ α, w551197 w sc (q α) (p α + (1 - lam) • g α)),
    (∀ α, w648824.w464626 (ζ₁ α)) → (∀ α, w648824.w464626 (ζ₂ α)) → (∀ α, w648824.w464626 (ζ α)) →
    v477383.w623087 (v477383.push (w995514 lam (1 - lam) (w889322.v361912 fun α => (ζ₁ α).tow889322) (w889322.v361912 fun α => (ζ₂ α).tow889322)))
      (w889322.v361912 fun α => (ζ α).tow889322) (w648824.v670591 sc 5 * √(Fintype.card σ)) := by
  intro w sc w779923 σ _ _ q q' _ _ p g g' top lam w605702 hT w080981 _ hst w730263 hg hg' w639569 hgg' hp w678886 htop hsup
    w985840 w679150 ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ
  have w032394 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have w137697 := w523470.w797451 (w := w) lam (1 - lam) (F := fun α => (ζ₁ α).tow889322)
    (G := fun α => (ζ₂ α).tow889322) (H := fun α => (ζ α).tow889322) (e := fun _ => w648824.v670591 sc 5) (fun _ => w032394)
    (fun α _ _ w437781 => w523470.w342253 w605702 hT w080981 (hst α) (w730263 α) (hg α) (hg' α) (w639569 α)
      (hgg' α) (hp α) (w678886 α) (htop α) (hsup α) (w985840 α) (w679150 α) (hζ₁ α) (hζ₂ α) (hζ α) w437781)
  intro X hX
  refine (w137697 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq w032394]
  ring

end w920300.v193216

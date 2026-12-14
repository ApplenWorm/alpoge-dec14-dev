module
public import P.M97227
public import P.M07382
public import P.M58307

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w131175
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def w743609 (w : w178017 L) {κ ν : Type} (pos : κ → ν) {ω : ℕ} (γ : ν) (z : κ → w778835 w.D ω) : 𝓞 L :=
  if h : ∃ α, pos α = γ then w136914 (w.v072991 1) (z h.choose) else 0

theorem w356441 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478)
      (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω),
      w896872 K w340002 a Λ X pos ω W →
    (∀ γ, w369767 (w367733 w X pos W γ)) ∧ (∀ γ, w369767 (X γ)) ∧
      (∀ γ, v780494 (fun t => w.w623945 1 (w367733 w X pos W γ) t ≠
        ((1 : ℕ) : 𝓞 L) * w.w623945 1 (X γ) t + w743609 w pos γ (fun α => W α t)) ≤ sc.τ / 4) ∧
      w080701.v050344 (fun o γ => X γ o) (Λ.v749107 X) := by
  classical
  refine ⟨0, fun c _ cF _ w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG => ?_⟩
  have w300802 := w250976.1 hG.w650407
  have hXs : ∀ γ, w369767 (X γ) := (w834876.1 w300802.1).1
  have hWs : ∀ α, w369767 (W α) := (w834876.1 w300802.2.1).1
  have w286148 : ∀ γ α, w369767 (v908891 (X γ) (W α)) := fun γ α =>
    w250976.2 ⟨hXs γ, hWs α, w300802.2.2.mono (fun t t' h => congrFun h γ) (fun t t' h => congrFun h α)⟩
  have w800729 : ∀ γ, w369767 (w367733 w X pos W γ) := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hl := w337875 (w.v072991 1) (w286148 γ h.choose) 1
      simp only [one_mul] at hl
      simpa only [w367733, dif_pos h] using hl
    · simpa only [w367733, dif_neg h] using hXs γ
  have hpr : ∀ γ, v780494 (fun t => w.w623945 1 (w367733 w X pos W γ) t ≠
      ((1 : ℕ) : 𝓞 L) * w.w623945 1 (X γ) t + w743609 w pos γ (fun α => W α t)) ≤ sc.τ / 4 := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hb := w864223.w500728 w (w286148 γ h.choose) 1
      have hs := hG.side h.choose
      rw [h.choose_spec] at hs
      have hQ : (0 : ℝ) < w340002 γ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (w340002 γ))
      refine le_trans (le_of_eq (w063112.w262259 fun o => ?_)) (hb.trans ?_)
      · simp only [w367733, w743609, dif_pos h, Nat.cast_one, Int.cast_one, one_mul]
      · simp only [Int.natAbs_one, Nat.cast_one, mul_one]
        rw [div_le_iff₀ hQ]
        linarith
    · rw [w063112.w030168]
      · linarith [sc.w282656]
      · intro o
        simp only [w367733, w743609, dif_neg h, Nat.cast_one, one_mul, add_zero, ne_eq, not_not]
  have hfix : w080701.v050344 (fun o γ => X γ o) (Λ.v749107 X) := by
    intro g hg
    show g • w381257 Finset.univ (fun γ => Λ.part γ (X γ)) = w381257 Finset.univ (fun γ => Λ.part γ (X γ))
    rw [w093033]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) (hXs γ)).mono (fun t t' h => congrFun h γ) g hg
  exact ⟨w800729, hXs, hpr, hfix⟩

end w883580.Field.v690086.w993584.w198344.w131175

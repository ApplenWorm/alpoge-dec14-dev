module
public import P.M29021
public import P.M44246
public import P.M18845
public import P.M24173
public import P.M05889
public import P.M24335

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w882517 (hH : w416668 L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478)
      (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω),
      w896872 K w340002 a Λ X pos ω W →
    ∀ (k : w328301) (w554734 w628812 : w036615), (∀ γ, w205776 k (X γ) = w367733 w X pos W γ) → (∀ α, w205776 k (W α) = W α) →
      w554734.Is (fun o α => X (pos α) o) → w628812.Is (fun o α => W α o) → w628812.w490609 (fun o γ => X γ o) →
      w554734.w490609 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      w560912.w746031 (w628812.top (w.A.res p.1.P)) (w628812.v480196 (w.A.res p.1.P)) (w.w420401 p (Λ.v749107 X)) ∧
        w530770 (w.w420401 p (Λ.v749107 X)) (w628812.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (w.w420401 p (Λ.v749107 X) ⊞₂ w628812.top (w.A.res p.1.P))) (w.w420401 p (Λ.v749107 X) ⊞₂ w628812.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        k • w.w420401 p (Λ.v749107 X) = w.w420401 p (Λ.v749107 (w367733 w X pos W)) ∧
        w560912.w746031 (w554734.top (w.A.res p.1.P)) (w554734.v480196 (w.A.res p.1.P)) (w.w420401 p (Λ.v749107 X)) ∧
        ∀ C, w747547 w p W C → 0 ≤ w530770 (w.w420401 p (Λ.v749107 X)) C := by
  obtain ⟨c1, h1⟩ := w540824.w406449 hH
  obtain ⟨c2, h2⟩ := w540824.w290200 hH
  obtain ⟨w915672, h3⟩ := w540824.w880020 hH
  obtain ⟨w905775, h4⟩ := w540824.w866862 hH
  obtain ⟨w383179, h5⟩ := w540824.w596260 hH
  obtain ⟨w550517, w911673⟩ := w540824.w430376 hH
  refine ⟨c1 + c2 + w915672 + w905775 + w383179 + w550517, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG k w554734 w628812 w012985 w074345 hBX w739831 w063057 w617189
  exact ⟨h1 c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG k w554734 w628812 w012985 w074345 hBX w739831 w063057 w617189, h2 c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG k w554734 w628812 w012985 w074345 hBX w739831 w063057 w617189, h3 c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG k w554734 w628812 w012985 w074345 hBX w739831 w063057 w617189, h4 c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG k w554734 w628812 w012985 w074345 hBX w739831 w063057 w617189, h5 c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG k w554734 w628812 w012985 w074345 hBX w739831 w063057 w617189, w911673 c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG k w554734 w628812 w012985 w074345 hBX w739831 w063057 w617189⟩

end w883580.Field.v690086.w993584.w198344

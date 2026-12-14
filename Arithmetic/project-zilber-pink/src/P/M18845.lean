module
public import P.M97227
public import P.M43700
public import P.M07382
public import P.M95616
public import P.M31853
public import P.M30270
public import P.M99695

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w540824
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w880020 (hH : w416668 L) :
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
      dist (k • (w.w420401 p (Λ.v749107 X) ⊞₂ w628812.top (w.A.res p.1.P))) (w.w420401 p (Λ.v749107 X) ⊞₂ w628812.top (w.A.res p.1.P)) ≤ 50 * sc.e := by
  obtain ⟨c1, h1⟩ := w131175.w832928 (L := L)
  obtain ⟨c2, h2⟩ := w131175.v993887 (L := L)
  obtain ⟨w915672, h3⟩ := w131175.w356441 (L := L)
  refine ⟨c1 + c2 + w915672, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG k w554734 w628812 w012985 w074345 hBX w739831 _ _
  have hE := h1 c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG
  obtain ⟨w660186, w251034, hlo, w718250, w336062, hcard⟩ := h2 c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG
  obtain ⟨hXs, w815779, hpr, hfix⟩ := h3 c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG
  have w759933 : w205776 k (fun o α => W α o) = fun o α => W α o := by
    funext o α
    exact congrFun (w074345 α) o
  have hindep : Indep (fun o γ => X γ o) (fun o α => W α o) :=
    w369767.v255836 (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.w650407
  have hc0 : (Λ.v749107 X).v463997 = 0 := (Λ.w657814 w815779).1
  have w418967 := w131175.w794591 w p hfix hc0 hindep w718250
  have hF : w628812.top (w.A.res p.1.P) = w851296 (w.A.res p.1.P) (fun o α => W α o) := w739831.top
  rw [hF, ← w418967]
  have hk : ∀ y : w.W.M.F, k • w.w420401 p y = w.w420401 p (k • y) := fun y => by
    rw [w058570.v050755, w058570.v050755]
    exact (v166225.w925127 (h := w.tov166225) p k y).symm
  rw [hk]
  refine (v166225.w586893 (h := w.tov166225) p _ _).trans ?_
  rw [w497732, w700113 k w718250, w759933, w864223.w827110 Λ X (w367733 w X pos W) w815779 k w012985]
  refine w.w689362 w660186 w251034 (fun i => (hG.w033691.1 i).1) (fun i m μ => (hG.w033691.1 i).2.2 m μ)
    (Λ.w657814 w815779) (Λ.w657814 hXs) w718250 w336062 hcard (fun γ z => w131175.w743609 w pos γ z)
    (m := 1) one_pos (by exact_mod_cast hlo) (fun γ => hpr γ) hE

end w883580.Field.v690086.w993584.w198344.w540824

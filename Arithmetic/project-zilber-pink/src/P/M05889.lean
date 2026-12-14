module
public import P.M97227
public import P.M34458
public import P.M28274
public import P.M98724
public import P.M30734
public import P.M88747
public import P.M74183
public import P.M33384
public import P.M51880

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

theorem w794425 {K : Type} [Field K] {W : w058570 K} {Ξ w264715 : W.M.F} (w943557 : w560912.w880964 Ξ w264715) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, w560912.w746031 Ξ w264715 (u i)) : w560912.w746031 Ξ w264715 (w381257 s u) := by
  apply w560912.w880964.w943628 w943557
  have h₁ := w667358 Ξ s u
  have h₂ := w667358 w264715 s u
  have h₀ : ∑ i ∈ s, (w530770 Ξ (u i) + w530770 w264715 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [w044525 Ξ, w044525 w264715]; exact w560912.w880964.v477196 w943557 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [w044525 (w381257 s u) Ξ, w044525 (w381257 s u) w264715]
  linarith

theorem w596260 (hH : w416668 L) :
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
      w560912.w746031 (w554734.top (w.A.res p.1.P)) (w554734.v480196 (w.A.res p.1.P)) (w.w420401 p (Λ.v749107 X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG k w554734 w628812 _ _ hBX _ _ w617189
  haveI : w.W.IsDense := w.w175832
  have hU : ∀ γ, w369767 (X γ) := (w834876.1 hG.w297900).1
  have w339905 : w560912.w880964 (w554734.top w.W) (w554734.v480196 w.W) := w979953 w.tov166225 w554734
  have w998640 : ∀ γ, w560912.w746031 (w554734.top w.W) (w554734.v480196 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      have hfix : w080701.v050344 (fun o α' => X (pos α') o) (Λ.part (pos α) (X (pos α))) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h α
      exact w392941 w.tov166225 w554734 (w352282.w576648 hBX hfix)
    · have hfix : w080701.v050344 (fun o => ((fun γ' : {γ // γ ∉ Set.range pos} => X γ'.1 o), fun α => W α o))
          (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun (congrArg Prod.fst h) ⟨γ, hγ⟩
      exact (w708877 w.tov166225 w554734 (Λ.w252960 _ _ (hU _)) (hfix.v187697 w617189)).1
  have w167635 : w560912.w746031 (w554734.top w.W) (w554734.v480196 w.W) (Λ.v749107 X) :=
    w794425 w339905 _ fun γ _ => w998640 γ
  have htop : w851296 w.W (fun o α => X (pos α) o) = w554734.top w.W := by
    simp only [w851296, w036615.top]
    rw [show Setoid.ker (fun o α => X (pos α) o) = w554734.v910903 from hBX]
  have hpu : w950391 w.tov166225 (w554734.top w.W) := htop ▸ w690848 (h := w.tov166225) (w036615.Is.v807956 hBX)
  have hr := w122012 w.tov166225 p w554734 1
  simp only [one_smul] at hr
  have hk := (w965826 w.tov166225 p hpu (w242078 w554734) w339905 w339905 w167635 hr).1
  rwa [w459508, w516407] at hk

end w883580.Field.v690086.w993584.w198344.w540824

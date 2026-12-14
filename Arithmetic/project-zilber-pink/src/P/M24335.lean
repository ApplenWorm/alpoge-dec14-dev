module
public import P.M97227
public import P.M34458
import P.M68071
import P.M30734
import P.M79006
import P.M49789
import P.M25480
import P.M74183
import P.M17797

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

theorem w434462 (w : w178017 L) {Δ : Type} {Z : w131897 → Δ} {ι : Type} (s : Finset ι) {u : ι → w.W.M.F}
    (hu : ∀ i ∈ s, w080701.v050344 Z (u i)) : w080701.v050344 Z (w381257 s u) := by
  unfold w381257
  have key : ∀ l : List ι, (∀ i ∈ l, w080701.v050344 Z (u i)) →
      w080701.v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact w834850 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact w181844.w005887 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w430376 (hH : w416668 L) :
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
      ∀ C, w747547 w p W C → 0 ≤ w530770 (w.w420401 p (Λ.v749107 X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG k w554734 w628812 _ _ _ w739831 _ _ C hC
  classical
  haveI : w.W.IsDense := Ext.w175832 w.tov166225.toExt
  obtain ⟨n, Γ, f, s, rfl⟩ := hC
  set w060009 : w131897 → ∀ γ, w778835 w.D (w340002 γ) := fun o γ => X γ o with w178899
  set w654877 : w131897 → κ → w778835 w.D ω := fun o α => W α o with w448513
  have w418712 : Indep w060009 w654877 := w369767.v255836 (E := w060009) (E' := w654877) hG.w650407
  have hU : ∀ γ, w369767 (X γ) := fun γ => ((w834876 (E := X)).mp hG.w297900).1 γ
  set y := Λ.v749107 X with hy
  have w726112 : w080701.v050344 w060009 y := by
    rw [hy]; unfold w883580.Field.v690086.w178017.w889322.v749107
    exact w434462 w _ fun γ _ => (Λ.fix γ (X γ) (hU γ)).mono (fun o o' h => congrFun h γ)
  have w791558 : Loc w654877 := w036615.Is.v807956 w739831
  have w220495 : ∀ i, 0 ≤ w530770 (w.w420401 p y) (w851296 (w.A.res p.1.P) fun o => f i (w654877 o)) := by
    intro i
    have hI : Indep w060009 (fun o => f i (w654877 o)) :=
      w418712.mono (fun _ _ h => h) (fun o o' h => congrArg (f i) h)
    have h0 : w530770 y (w851296 w.W fun o => f i (w654877 o)) = 0 := (w075432 (W := w.W) hI w726112).2
    have hle : w530770 y (w851296 w.W fun o => f i (w654877 o)) ≤
        w530770 (w.tov166225.w420401 p y) (w.tov166225.w420401 p (w851296 w.W fun o => f i (w654877 o))) :=
      (w560912.w023146 _ (fun S => (w.tov166225.res p).w884336 S) (w.tov166225.res p).w771813 _ _).1
    have hloc : Loc fun o => f i (w654877 o) := w791558.comp (f i)
    rw [w883580.Field.v690086.w993584.w405871 w.tov166225 p hloc, h0] at hle
    exact hle
  refine le_trans ?_ (w080701.w667358 (w.w420401 p y) Finset.univ _)
  refine Finset.sum_nonneg fun i _ => ?_
  rw [w903466.w659468]
  exact mul_nonneg (s i).2 (w220495 i)

end w883580.Field.v690086.w993584.w198344.w540824

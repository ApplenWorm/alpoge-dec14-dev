import P.M63113
import P.M84161
import P.M48730

open MeasureTheory
noncomputable section
namespace w403962
open w357961 w357961.w075803

def w491380 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → w226370) (I : Finset v642603)
  (π : ℝ), (∀ α, DependsOn (Z α) (I : Set v642603)) → (∀ α, DependsOn (Z' α) (I : Set v642603)) →
  w514042 (w237030 Z) (w237030 Z') ≤ π →
  ∃ g : w354531, Renaming g.1 I ∧ w587580 (w982874 g Z) Z' π

def w165159 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → w226370) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → w514042 (w237030 Z) (w237030 Z') ≤ π →
  ∃ g : w354531, w587580 (w982874 g Z) Z' π

def w455603 : Prop := ∀ (X : w226370) (x π : ℝ), w301791 X x π → 0 ≤ x →
  ∃ g : w354531, v780494 (fun ω => w205776 g (w080701.v339805 x 0) ω ≠ X ω) ≤ π

def w226577 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → w226370)
  (z : σ → ℝ) (π π' : ℝ), w265253 Z z π → w265253 Z' z π' →
  ∃ g : w354531, w587580 (w982874 g Z) Z' (π + π')

private theorem w371728 {σ : Type} (g : w354531) (Z Z' : σ → w226370) (π : ℝ)
    (h : w682678.real {ω | w205776 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    w587580 (w982874 g Z) Z' π := by
  unfold w587580 v780494
  refine le_of_eq_of_le (congrArg w682678.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl

private instance w073692 {σ : Type} (Z : σ → w226370) :
    IsProbabilityMeasure (w237030 Z) := by
  unfold w237030
  infer_instance

theorem w159422 : w491380 := by
  intro σ _ Z Z' I π w512847 hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set v642603) := fun _ _ e => funext fun α => w512847 α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set v642603) := fun _ _ e => funext fun α => hZ' α e
  have m := w208564 ⟨I, d⟩
  have m' := w208564 ⟨I, d'⟩
  obtain ⟨g, hg, hoff⟩ := w080701.w872715 d d' (ε := π) fun A => by
    have := w432948 (w237030 Z) (w237030 Z') A
    rw [w237030, w237030, map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, w371728 g Z Z' π hoff⟩

theorem w478843 : w165159 := by
  intro σ _ Z Z' π w512847 hZ' hπ
  obtain ⟨g, hg⟩ := w274642 (w080701.Loc.v361912 w512847) (w080701.Loc.v361912 hZ')
  exact ⟨g, w371728 g Z Z' π (hg.trans hπ)⟩

theorem w634740 : w455603 := by
  intro X x π hX hx
  have w702372 := w700974.w373917 x
  obtain ⟨g, hg⟩ := w274642 w702372 hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (w460993 _ (w631431 x) _).trans ?_
  rw [w215416 (w631431 x)]
  linarith [w700974.w801650 hx, hX.2]

theorem w421510 : w226577 := by
  intro σ _ Z Z' z π π' w512847 hZ'
  refine w478843 Z Z' (π + π') w512847.1 hZ'.1 ?_
  refine (w460993 _ (Measure.pi fun α => w631431 (z α)) _).trans ?_
  rw [w215416 (Measure.pi fun α => w631431 (z α))]
  exact add_le_add w512847.2 hZ'.2

end w403962

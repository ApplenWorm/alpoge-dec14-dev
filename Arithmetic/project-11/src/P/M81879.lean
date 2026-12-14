import P.M63113
import P.M84161
import P.M66599
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace w403962
open w357961 w357961.w075803

def w064867 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → w226370)
  (z : σ → ℝ) (π : ℝ), w265253 Z z π → ∀ e : τ ↪ σ, w265253 (Z ∘ e) (z ∘ e) π

def w006160 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → w226370)
  (z : σ → ℝ) (π : ℝ), w265253 Z z π → ∀ α, w301791 (Z α) (z α) π

def w186989 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → w226370)
  (z : σ → ℝ) (π : ℝ), w265253 Z z π → ∀ g : w354531, w265253 (w982874 g Z) z π

def w654923 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → w226370)
  (z : σ → ℝ) (π π' : ℝ), w265253 Z z π → (∀ α, Loc (Z' α)) → w587580 Z Z' π' →
  w265253 Z' z (π + π')

def w011765 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → w226370) (π : ℝ),
  w587580 Z Z' π → ∀ f : τ → (σ → ℤ) → ℤ,
  w587580 (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def w717028 : Prop := ∀ (X : w226370) (x π : ℝ), w301791 X x π →
  v780494 (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def w138706 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → w226370) (π : ℝ),
  w587580 Z Z' π → w587580 Z' Z π

def w404008 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → w226370) (π π' : ℝ),
  w587580 Z Z' π → w587580 Z' Z'' π' → w587580 Z Z'' (π + π')

def w267573 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → w226370) (E : σ → w131897 → ZMod q) (p p' : ℝ), w239044 q Z E p → p ≤ p' → w239044 q Z E p'

def w331251 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → w226370) (π : ℝ)
  (g : w354531), (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → w587580 Z Z' π →
  w587580 (w982874 g Z) (w982874 g Z') π

def w576264 : Prop := ∀ {σ : Type} (g g' : w354531) (Z : σ → w226370),
  w982874 (g * g') Z = w982874 g (w982874 g' Z)

def w366751 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → w226370) (z : σ → ℝ)
  (π π' : ℝ), w265253 Z z π → π ≤ π' → w265253 Z z π'

private theorem w073692 {σ : Type} [Finite σ] {Z : σ → w226370}
    (l : ∀ α, Loc (Z α)) : IsProbabilityMeasure (w237030 Z) :=
  have := Fintype.ofFinite σ
  (Measure.isProbabilityMeasure_map_iff (w628370 l).aemeasurable).2 inferInstance

private def w466821 (g : w354531) : w131897 ≃ᵐ w131897 where
  toEquiv := g.1.symm
  measurable_toFun := w194019 g⁻¹
  measurable_invFun := w194019 g

theorem w386967 : w064867 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have := w073692 h.1
  have h1 : w237030 (Z ∘ e) = (w237030 Z).map fun x b => x (e b) := by
    rw [w237030, w237030, Measure.map_map Measurable.of_discrete (w628370 h.1)]
    rfl
  rw [h1, show (Measure.pi fun b => w631431 ((z ∘ e) b)) = _ from
    (w141586 (fun α => w631431 (z α)) e).symm]
  exact (w095889 _ _ _).trans h.2

theorem w636257 : w006160 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have := w073692 h.1
  have h1 : w682678.map (Z α) = (w237030 Z).map fun x => x α := by
    rw [w237030, Measure.map_map Measurable.of_discrete (w628370 h.1)]
    rfl
  rw [h1, ← (measurePreserving_eval (fun α => w631431 (z α)) α).map_eq]
  exact (w095889 _ _ _).trans h.2

theorem w661388 : w186989 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).w205776 g, ?_⟩
  have e : w237030 (w982874 g Z) = w237030 Z := by
    have h' := Measure.map_map (μ := w682678) (w628370 h.1) (w194019 g⁻¹)
    rw [w376822] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem w955458 : w654923 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := w073692 h.1
  have := w073692 l'
  have h1 : w514042 (w237030 Z') (w237030 Z) ≤ π' := by
    refine (w634201 (w080701.Loc.v361912 l') (w080701.Loc.v361912 h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  linarith [h.2, w460993 (w237030 Z') (w237030 Z) (Measure.pi fun α => w631431 (z α))]

theorem w472476 : w011765 := by
  intro σ τ _ Z Z' π h f
  refine le_trans (measureReal_mono fun ω ⟨β, hβ⟩ => ?_) h
  by_contra hc
  exact hβ (congrArg (f β) (funext fun α => not_not.1 fun hα => hc ⟨α, hα⟩))

theorem w217295 : w717028 := by
  intro X x π ⟨hl, ht⟩
  have key := w432948 (w682678.map X) (w631431 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (w208564 hl) MeasurableSet.of_discrete,
    measureReal_def (w631431 _), w594725.w933018, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem w938751 : w138706 := by
  intro σ _ Z Z' π h
  refine le_trans (measureReal_mono fun ω ⟨α, hα⟩ => ?_) h
  exact ⟨α, Ne.symm hα⟩

theorem w504405 : w404008 := by
  intro σ _ Z Z' Z'' π π' h h'
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (measureReal_mono fun ω (hω : ∃ α, Z α ω ≠ Z'' α ω) => ?_)
    (measureReal_union_le (μ := w682678) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω})
  obtain ⟨α, hα⟩ := hω
  by_cases h1 : Z α ω = Z' α ω
  · exact Or.inr ⟨α, h1 ▸ hα⟩
  · exact Or.inl ⟨α, h1⟩

theorem w645023 : w267573 := fun _ _ _ _ _ _ h hp => ⟨h.1, h.2.trans hp⟩

theorem w519504 : w331251 := by
  intro σ _ Z Z' π g _ _ h
  have hP : w682678.map (w466821 g) = w682678 := w376822 g⁻¹
  refine le_of_eq_of_le ?_ h
  change w682678.real (w466821 g ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = _
  rw [measureReal_def, ← (w466821 g).map_apply, hP]
  rfl

theorem w189131 : w576264 := fun _ _ _ => rfl

theorem w295551 : w366751 :=
  fun _ _ _ _ h le => ⟨h.1, h.2.trans le⟩

end w403962

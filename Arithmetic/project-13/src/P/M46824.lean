import P.M94441
import P.M51753
import P.M17797

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w439130.E

namespace w643152
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def w142043 (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def v813967 (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def w213154 (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def w320320 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (w213154 α (0, c.2)), c.2)

theorem w926388 (α : σ) (x : σ → ℤ) : w213154 α (v813967 α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [w213154, v813967]
  · simp [w213154, v813967, hβ]

theorem w373480 (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    v813967 α (w142043 α f x) = w320320 α f (v813967 α x) := by
  refine Prod.ext ?_ ?_
  · show w142043 α f x α = x α + f (w213154 α (0, fun b => x b))
    rw [w142043, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [w213154, hi']
  · funext b
    show w142043 α f x b = x b
    rw [w142043, Function.update_of_ne b.2]

theorem w071877 (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    w514042 μ ν ≤ w514042 (μ.map (v813967 α)) (ν.map (v813967 α)) := by
  haveI : IsProbabilityMeasure (μ.map (v813967 α)) :=
      w907239 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (v813967 α)) :=
      w907239 Measurable.of_discrete
  have h := w095889 (μ.map (v813967 α)) (ν.map (v813967 α)) (w213154 α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : w213154 α ∘ v813967 α = id := funext fun x => w926388 α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem w345880 (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => w631431 (z β)).map (v813967 α) =
      (w631431 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => w631431 (z b)) := by
  have h := w594725.w865550 (fun β => w631431 (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => w631431 (z β)).map (fun x => x α) = w631431 (z α) :=
    (measurePreserving_eval (fun β => w631431 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => w631431 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => w631431 (z b) :=
    w594725.w141586 (fun β => w631431 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem w105571 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => w631431 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => w631431 (w b)) (w594725.w933018 (w b))]
  simp

end w643152
open w643152

theorem w655268 : w155230 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := w628370 h.1
  have w595136 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (w080701.Loc.v361912 h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have w451795 : v008408 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (v008408 Z).map (w142043 α f) := by
    unfold v008408
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [w142043]
    · simp [w142043, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (v008408 Z) := w907239 hl
  haveI : IsProbabilityMeasure ((v008408 Z).map (w142043 α f)) :=
    w907239 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => w631431 (z β)).map (w142043 α f)) :=
    w907239 Measurable.of_discrete
  rw [w451795]
  have h1 : w514042 ((v008408 Z).map (w142043 α f)) ((Measure.pi fun β => w631431 (z β)).map (w142043 α f)) ≤ π :=
    (w095889 _ _ _).trans h.2
  have h2 : w514042 ((Measure.pi fun β => w631431 (z β)).map (w142043 α f))
      (Measure.pi fun β => w631431 (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (w071877 α _ _).trans ?_
    have e : ((Measure.pi fun β => w631431 (z β)).map (w142043 α f)).map (v813967 α) =
        ((Measure.pi fun β => w631431 (z β)).map (v813967 α)).map (w320320 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (w373480 α f hf)
    rw [e, w345880]
    have hb : (Measure.pi fun b : {b // b ≠ α} => w631431 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            w105571 _
    have hs := w985434 (w631431 (z α)) (w631431 (z α))
        (Measure.pi fun b : {b // b ≠ α} => w631431 (z b))
      (fun w x => x + f (w213154 α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (w213154 α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [w213154, (Real.exp_pos _).le]
          · simpa [w213154, hβ] using hw' ⟨β, hβ⟩
        refine (w966531 (z α) (f (w213154 α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (w460993 _ _ _).trans (add_le_add h1 h2)

end w439130.E.v973332

import P.M63113
import P.M84161
import P.M17797
import P.M74467
import P.M66599
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.UniformSpace.Uniformizable

open MeasureTheory
noncomputable section
namespace w403962
open w357961 w357961.w075803

def w858697 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370)
  (z : σ → ℝ) (π : ℝ), w265253 Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    w265253 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z
      (π + 2 * N / Real.exp (z α))

def w856452 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370)
  (z : σ → ℝ) (π : ℝ), w265253 Z z π → ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ,
  w265253 (w626543 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

private theorem w466855 {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : A ≃ B) :
    w514042 μ ν ≤ w514042 (μ.map e) (ν.map e) := by
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete] using
    w095889 (μ.map e) (ν.map e) e.symm

private theorem w447244 {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → ℝ)
    (α : σ) : (Measure.pi fun β => w631431 (z β)).map (Equiv.funSplitAt α ℤ) =
      (w631431 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => w631431 (z b)) := by
  have h := w594725.w865550 (fun β => w631431 (z β)) α (Subtype.val : {b // b ≠ α} → σ)
    fun b => b.2
  have h' : (Measure.pi fun β => w631431 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => w631431 (z b) :=
    w594725.w141586 _ (Function.Embedding.subtype _)
  rw [(measurePreserving_eval (fun β => w631431 (z β)) α).map_eq, h'] at h
  exact h

private theorem w396206 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => w631431 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => w631431 (w b)) (w594725.w933018 (w b))]
  simp

theorem w403868 : w858697 := by
  intro σ _ _ Z z π h α f hf N hN
  have w595136 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  set P := Measure.pi fun β => w631431 (z β)
  set s := Equiv.funSplitAt α ℤ
  set g : (σ → ℤ) → σ → ℤ := fun v => Function.update v α (v α + f v)
  refine ⟨fun β => ?_, ?_⟩
  · rcases eq_or_ne β α with rfl | hβ
    · rw [Function.update_self]
      exact (w080701.Loc.v361912 h.1).comp fun v : σ → ℤ => v β + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hl := w628370 h.1
  have w451795 : w237030 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (w237030 Z).map g := by
    rw [w237030, w237030, Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    rcases eq_or_ne β α with rfl | hβ <;> simp [g, *]
  have hshift : w514042 (P.map g) P ≤ 2 * N / Real.exp (z α) := by
    have hsg : (P.map g).map s = (P.map s).map fun c => (c.1 + f (s.symm (0, c.2)), c.2) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext v
      refine Prod.ext ?_ (funext fun b => ?_)
      · simp only [Function.comp_apply, g, s, Equiv.funSplitAt_apply, Function.update_self]
        congr 1
        refine hf fun β hβ => ?_
        simp [Set.mem_compl_singleton_iff.mp hβ]
      · simp [g, s, Function.update_of_ne b.2]
    refine (w466855 _ _ s).trans ?_
    rw [hsg, w447244]
    have hs := w985434 (w631431 (z α)) (w631431 (z α))
      (Measure.pi fun b : {b // b ≠ α} => w631431 (z b)) (fun w x => x + f (s.symm (0, w)))
      {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) fun w hw => by
        refine (w966531 (z α) _).trans ?_
        gcongr
        refine hN _ fun β => ?_
        rcases eq_or_ne β α with rfl | hβ
        · simp [s, (Real.exp_pos _).le]
        · simpa [s, hβ] using not_lt.1 fun hb => hw ⟨⟨β, hβ⟩, hb⟩
    rwa [w396206, add_zero] at hs
  have : IsProbabilityMeasure (w237030 Z) := by unfold w237030; infer_instance
  rw [w451795]
  exact (w460993 _ _ _).trans (add_le_add ((w095889 _ _ _).trans h.2) hshift)

theorem w893123 : w856452 := by
  intro σ _ _ Z z π h α γ w713276 χ
  have key := w403868 Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr w713276.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) fun v w573381 => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (w573381 γ) (abs_nonneg _)
  rw [Real.exp_sub, ← mul_div_assoc, mul_assoc]
  simpa [w626543] using key

end w403962

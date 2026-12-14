module

public import P.M86723

@[expose] public section

noncomputable section

open scoped BigOperators

namespace w920300.w983446

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]


private theorem w626400 {η' : ℝ} {f : ℝ → ℝ} (hf : w425501 η' f) : Measurable f := by
  have e : f = (fun k : ℤ => f (η' * k)) ∘ (fun u : ℝ => ⌊u / η'⌋) := funext hf
  rw [e]
  exact (measurable_of_countable _).comp ((Int.floor_mono.measurable).comp (measurable_id.div_const η'))

private theorem w395253 {a b : ℝ → ℝ} {B : ℝ} (U : ℝ) (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, |a u| ≤ B) (w917417 : ∀ u, |b u| ≤ B) :
    IntervalIntegrable (fun u => a u * b u * Real.exp (-u)) MeasureTheory.volume 0 U := by
  have he : IntervalIntegrable (fun u => Real.exp (-u)) MeasureTheory.volume 0 U :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegrable_iff] at he ⊢
  refine MeasureTheory.Integrable.bdd_mul (c := B * B) he (ha.mul hb).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hab 0)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hab u) (w917417 u) (abs_nonneg _) hB

theorem w504315 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) {η' B : ℝ} (hη : 0 < η') (f f' g g' : G → ℝ → ℝ)
    (hf : ∀ τ, w425501 η' (f τ)) (hf' : ∀ τ, w425501 η' (f' τ)) (hg : ∀ τ, w425501 η' (g τ))
    (hg' : ∀ τ, w425501 η' (g' τ)) (hfb : ∀ τ u, |f τ u| ≤ B) (w794815 : ∀ τ u, |f' τ u| ≤ B)
    (hgb : ∀ τ u, |g τ u| ≤ B) (w840669 : ∀ τ u, |g' τ u| ≤ B) :
    w438198 sh K₀ Z U (f + f') (g + g') =
      w438198 sh K₀ Z U f g + w438198 sh K₀ Z U f g' + w438198 sh K₀ Z U f' g +
        w438198 sh K₀ Z U f' g' := by
  have key : ∀ (p j : ℕ) (c τ : G),
      ∫ u in (0 : ℝ)..U, (f + f') τ (u - j * Real.log p) * (g + g') (c ^ j * τ) u * Real.exp (-u) =
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) := by
    intro p j c τ
    have w187845 : Measurable (fun u => f τ (u - (j : ℝ) * Real.log p)) := (w626400 (hf τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have mf' : Measurable (fun u => f' τ (u - (j : ℝ) * Real.log p)) := (w626400 (hf' τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have w894435 := w626400 (hg (c ^ j * τ))
    have w245592 := w626400 (hg' (c ^ j * τ))
    have w674330 := w395253 U w187845 w894435 (fun u => hfb τ _) (hgb _)
    have w399631 := w395253 U w187845 w245592 (fun u => hfb τ _) (w840669 _)
    have w514551 := w395253 U mf' w894435 (fun u => w794815 τ _) (hgb _)
    have w532452 := w395253 U mf' w245592 (fun u => w794815 τ _) (w840669 _)
    rw [← intervalIntegral.integral_add w674330 w399631, ← intervalIntegral.integral_add (w674330.add w399631) w514551,
      ← intervalIntegral.integral_add ((w674330.add w399631).add w514551) w532452]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  unfold w438198
  simp_rw [key]
  simp only [mul_add, Finset.sum_add_distrib]

end w920300.w983446

import P.M12101

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w503146

theorem w769385 {V : Type} [AddCommGroup V] [Module ℂ V] (N : Submodule ℂ V) {k : ℕ} (q : Fin k → V) :
    ∃ l : V →ₗ[ℂ] (Fin k → ℂ), ∀ v, (∃ t ∈ Submodule.span ℂ (range q), v - t ∈ N) → l v = 0 → v ∈ N := by
  let T : (Fin k → ℂ) →ₗ[ℂ] V ⧸ N := N.mkQ ∘ₗ Fintype.linearCombination ℂ q
  obtain ⟨g₀, hg₀⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨g, hg⟩ := g₀.exists_extend
  refine ⟨g ∘ₗ N.mkQ, ?_⟩
  rintro v ⟨t, ht, w573381⟩ hl
  rw [← Fintype.range_linearCombination] at ht
  obtain ⟨c, rfl⟩ := ht
  have hm : N.mkQ v ∈ LinearMap.range T := ⟨c, ((Submodule.Quotient.eq N).2 w573381).symm⟩
  have h0 : g₀ ⟨_, hm⟩ = 0 := by rw [← hg]; exact hl
  have h1 := LinearMap.congr_fun hg₀ ⟨_, hm⟩
  rw [LinearMap.comp_apply, h0, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero N).1 (congrArg Subtype.val h1).symm

theorem w008413 (n μ : ℕ) (ξ : v506607 n) : ∃ l : (v506607 n → ℂ) →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ),
    ∀ g : v506607 n → ℂ, AnalyticAt ℂ g ξ → l g = 0 → ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ‖g ζ‖ ≤ C * ‖ζ - ξ‖ ^ μ := by
  obtain ⟨q, hq⟩ := w813070 n μ ξ
  let N : Submodule ℂ (v506607 n → ℂ) :=
    { carrier := {g | g =O[𝓝 ξ] fun ζ => ‖ζ - ξ‖ ^ μ}
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := Asymptotics.isBigO_zero _ _
      smul_mem' := fun c _ hf => hf.const_smul_left c }
  obtain ⟨l, hl⟩ := w769385 N q
  refine ⟨l, fun g hg h0 => ?_⟩
  obtain ⟨C, hC⟩ := Asymptotics.IsBigO.bound (hl g (hq g hg) h0)
  exact ⟨C, hC.mono fun ζ hζ => by simpa using hζ⟩

end w503146

end w439130.w705092.v776857

module
public import P.M58672

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w919496
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w040767

theorem w827473 {F G : w628217 Λ M → w628217 Λ M → ℝ} (hF : Continuous fun p : w628217 Λ M × w628217 Λ M => F p.1 p.2)
    (hG : Continuous fun p : w628217 Λ M × w628217 Λ M => G p.1 p.2)
    (h : ∀ f (c c' : w569116 M), F (c.w034975 Λ f) (c'.w034975 Λ f) ≤ G (c.w034975 Λ f) (c'.w034975 Λ f)) (ξ η : w628217 Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', hc, hc'⟩ := w628217.w973904 ξ η (half_pos hε) 0
  exact ⟨(c.w034975 Λ f, c'.w034975 Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

theorem w222796 {F G : w628217 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : w569116 M), F (c.w034975 Λ f) ≤ G (c.w034975 Λ f)) (ξ : w628217 Λ M) : F ξ ≤ G ξ :=
  w827473 (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : w628217 Λ M) (s : OnePoint K) (z z' : M.F)

theorem w831344 : w628217.v748064 s (0 : M.F) ξ = 0 := by
  have hc : w628217.w220534 Λ (0 : M.F) = 0 := w196176.1 (by rw [← w628217.w528274 _ s, w628217.w714518, w986523])
  have h0 (x : w775528 Λ M) : w775528.v748064 s (0 : M.F) x = 0 := le_antisymm
    (by simpa [w087532] using w845512 s 0 x)
    (by simpa [hc, w087532] using w414351 s 0 x)
  simp [w628217.v748064, w560912.w615686, h0]

theorem w168996 : w628217.v748064 s z ξ - w628217.v748064 s z η ≤ w225675 z * dist ξ η := by
  have clip (A : ℝ≥0) : w628217.v748064 s (z.v311397 A) ξ - w628217.v748064 s (z.v311397 A) η ≤ w225675 (z.v311397 A) * dist ξ η := by
    refine w827473 (F := fun ξ η => w628217.v748064 s (z.v311397 A) ξ - w628217.v748064 s (z.v311397 A) η)
      (G := fun ξ η => w225675 (z.v311397 A) * dist ξ η) ?_ (continuous_const.mul continuous_dist)
      (fun f c c' => ?_) ξ η
    · exact ((w318174 s z A).comp continuous_fst).sub
        ((w318174 s z A).comp continuous_snd)
    · have q := w589115 (Λ := Λ) c c' f s (z.v311397 A) 0
      rwa [w831344, w831344, sub_zero, sub_zero] at q
  exact le_of_tendsto_of_tendsto' ((w499987 ξ s z).sub (w499987 η s z))
    (((w560912.w805022 z).dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem w516575 : Continuous (w628217.v748064 s z : w628217 Λ M → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (w225675 z).toNNReal) fun ξ η => ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff, Real.coe_toNNReal _ (w603083 z)]
  exact ⟨w168996 ξ η s z, dist_comm ξ η ▸ w168996 η ξ s z⟩

theorem w899967 : Continuous fun ξ : w628217 Λ M => ξ.v892529 s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η => by simpa using w628217.w348189 ξ η s).continuous

end w040767
end w904492
end w357961

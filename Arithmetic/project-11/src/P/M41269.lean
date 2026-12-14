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
  obtain ⟨f, -, c, c', w305471, w040689⟩ := w628217.w973904 ξ η (half_pos hε) 0
  exact ⟨(c.w034975 Λ f, c'.w034975 Λ f), h f c c', (max_le w305471 w040689).trans_lt (half_lt_self hε)⟩

theorem w222796 {F G : w628217 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : w569116 M), F (c.w034975 Λ f) ≤ G (c.w034975 Λ f)) (ξ : w628217 Λ M) : F ξ ≤ G ξ :=
  w827473 (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : w628217 Λ M) (s : OnePoint K) (z z' : M.F)

theorem w831344 : w628217.v748064 s (0 : M.F) ξ = 0 := by simp [w628217.v748064, w560912.w615686, w775528.w179061]

theorem w168996 : w628217.v748064 s z ξ - w628217.v748064 s z η ≤ w225675 z * dist ξ η := by
  have clip : ∀ A : ℝ≥0, w628217.v748064 s (z.v311397 A) ξ - w628217.v748064 s (z.v311397 A) η ≤ dist (z.v311397 A) 0 * dist ξ η := fun A =>
    w827473 (F := fun ξ η => w628217.v748064 s (z.v311397 A) ξ - w628217.v748064 s (z.v311397 A) η)
      (G := fun ξ η => dist (z.v311397 A) 0 * dist ξ η)
      (((w318174 s z A).comp continuous_fst).sub ((w318174 s z A).comp continuous_snd))
      (continuous_dist.const_mul _)
      (fun f c c' => by simpa only [w831344, sub_zero] using w589115 c c' f s (z.v311397 A) 0) ξ η
  exact le_of_tendsto_of_tendsto' ((w499987 ξ s z).sub (w499987 η s z))
    ((z.w805022.dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem w516575 : Continuous (w628217.v748064 s z : w628217 Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (w225675 z) fun ξ η => sub_le_iff_le_add'.1 (w168996 ξ η s z)).continuous

theorem w899967 : Continuous fun ξ : w628217 Λ M => ξ.v892529 s :=
  (LipschitzWith.mk_one fun ξ η => w628217.w348189 ξ η s).continuous

end w040767
end w904492
end w357961

module

public import P.M67200

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w919496
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w040767

variable (ξ η : w628217 Λ M) (s : OnePoint K) (z z' : M.F) (x : w775528 Λ M)

section Density
@[reducible] local instance w124867 : MetricSpace (w775528 Λ M) := w919496.v424952

private theorem w174220 {Y : Type*} [PseudoMetricSpace Y] {F : w775528 Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(v560712 x y)) : Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim : Tendsto (fun x => v560712 x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C

private theorem w355054 : Continuous (w775528.v748064 s z : w775528 Λ M → ℝ) := w174220 (w225675 z) fun x y =>
  abs_sub_le_iff.2 ⟨w775528.w253446 s z x y, w640794 x y ▸ w775528.w253446 s z y x⟩

private theorem w419934 : Continuous (w560912.v777704 : w775528 Λ M → w628217 Λ M) := w174220 1 fun x y => by
  rw [← w560912.w403311, Real.sqrt_sq dist_nonneg, one_mul]

private theorem w902799 {F G : w775528 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : w569116 M), c.w034975 Λ f = w560912.v777704 x → F x ≤ G x) (x : w775528 Λ M) : F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, w305471, -⟩ := w775528.w575954 x x (half_pos hε)
  exact ⟨_, h _ f _ (w182860 𝔟 fin f), w305471.trans_lt (half_lt_self hε)⟩

theorem w414351 : w530770 (w560912.v777704 x) (w628217.w220534 Λ z) ≤ w775528.v748064 s z x := by
  refine w902799 (w491093.comp (w419934.prodMk continuous_const)) (w355054 s z)
    (fun x f c e => ?_) x
  have := w939227 (Λ := Λ) c f s 0 z
  rwa [e, w305512, w263436, w263436, w775528.w179061, zero_add, w044525] at this

theorem w845512 : w775528.v748064 s z x ≤ w530770 (w560912.v777704 (x.1 s)) z := by
  have fib : ∀ x : w775528 Λ M, w628217.v892529 (w560912.v777704 x) s = w560912.v777704 (x.1 s) := fun x => w560912.w051598 ..
  have cont : Continuous fun x : w775528 Λ M => w628217.v892529 (w560912.v777704 x) s :=
    (w560912.w670827 (w775528.ev s) (w775528.w415611 s) (w775528.w040380 s)).continuous.comp w419934
  rw [← fib]
  refine w902799 (w355054 s z) (w491093.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := w863565 (Λ := Λ) c f s z
  rwa [e, w263436, w044525] at this

theorem w228306 : w775528.v748064 s z x - w775528.v748064 s z' x ≤ dist z z' * w225675 (w560912.v777704 x) := by
  refine w902799 ((w355054 s z).sub (w355054 s z'))
    ((w419934.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := w897957 (Λ := Λ) c f s z z'
  rwa [e, w263436, w263436] at this
end Density

theorem w792600 : Continuous fun z : M.F => w775528.v748064 s z x := by
  refine (LipschitzWith.of_le_add_mul' (w225675 (w560912.v777704 x)) fun z z' => ?_).continuous
  linarith [w228306 s z z' x]

theorem w307784 : Measurable fun a => w775528.v748064 s z (ξ.step a) := by
  have w028214 : ∀ {y y' : M.F}, y ≤ y' → Measurable fun a => w775528.v748064 s y' (ξ.step a) - w775528.v748064 s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [w775528.w499933 s (ξ.anti hab) h]
  simpa [w775528.w179061] using (w028214 (le_sup_right : 0 ≤ z ⊔ 0)).fun_sub (w028214 (le_sup_left : z ≤ z ⊔ 0))

theorem w776798 : Integrable (w560912.w965619 (w775528.v748064 s z) ξ) := by
  refine w560912.w091869 (w307784 ξ s z) ?_ ?_
    fun a => ⟨w414351 s z _, w845512 s z _⟩
  · simpa only [w391850, w628217.w220534, w560912.w274516] using w560912.w527455 ξ (w628217.w220534 Λ z)
  · simpa only [w391850] using! w560912.w527455 (ξ.v892529 s) z

private theorem w895315 {z₁ z z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |w560912.w965619 (w775528.v748064 s z) ξ a| ≤ |w560912.w965619 (w775528.v748064 s z₁) ξ a| + |w560912.w965619 (w775528.v748064 s z₂) ξ a| := by
  simp only [w560912.w965619]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [w775528.w499933 s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [w775528.w499933 s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [w253695] using w775528.w499933 s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [w253695] using w775528.w499933 s (bot_le : ⊥ ≤ ξ.step a) h₂

theorem w499987 : Tendsto (fun A : ℝ≥0 => w628217.v748064 s (z.v311397 A) ξ) atTop (𝓝 (w628217.v748064 s z ξ)) := by
  simp only [w628217.v748064, w560912.w424210 (w776798 ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (w776798 ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => w895315 ξ s (z.w980089 A).1 (z.w980089 A).2 a)
    ((w776798 ξ s _).abs.add (w776798 ξ s _).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : w775528 Λ M, Tendsto (fun A : ℝ≥0 => w775528.v748064 s (z.v311397 A) x) atTop (𝓝 (w775528.v748064 s z x)) := fun x =>
    ((w792600 s x).tendsto z).comp z.w805022
  simp only [w560912.w965619]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

private theorem w095898 {R : ℝ} (hz : z.v804745 R) (x y : w775528 Λ M) (h : y ≤ x) :
    |w775528.v748064 s z x - w775528.v748064 s z y| ≤ R * (val x - val y) := by
  have const : ∀ c (x : w775528 Λ M), w775528.v748064 s (w560912.const c : M.F) x = c * val x := fun c x => by
    rw [← w560912.w787464, w775528.w142629, w775528.w179061, zero_add]
  have low := w775528.w499933 s h (z := w560912.const (-R)) (z' := z) fun a => by
    rw [w560912.w683294]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := w775528.w499933 s h (z := z) (z' := w560912.const R) fun a => by
    rw [w560912.w683294]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith

theorem w318174 (A : ℝ≥0) : Continuous (w628217.v748064 s (z.v311397 A) : w628217 Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(v296260 (w775528 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (w560912.w868714 A.coe_nonneg
    (w637229 (w095898 s _ (z.w750666 A))) (w776798 ξ s _) (w776798 η s _))

end w040767
end w904492
end w357961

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
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(v560712 x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : w775528 Λ M => dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x₀) this

private theorem w653642 {L : Type*} [w694147 L] (S T : L) : dist (w560912.v777704 S) (w560912.v777704 T) = √(v560712 S T) := by
  rw [← w560912.w403311, Real.sqrt_sq dist_nonneg]

private theorem w355054 : Continuous (w775528.v748064 s z : w775528 Λ M → ℝ) :=
  w174220 (w225675 z) fun x y => abs_sub_le_iff.2
    ⟨w775528.w253446 s z x y, w919496.w640794 x y ▸ w775528.w253446 s z y x⟩

private theorem w419934 : Continuous (w560912.v777704 : w775528 Λ M → w628217 Λ M) :=
  w174220 1 fun x y => by rw [w653642, one_mul]

private theorem w644750 : Continuous fun x : w775528 Λ M => w560912.v777704 (x.1 s) :=
  w174220 1 fun x y => by
    rw [w653642, one_mul]
    exact Real.sqrt_le_sqrt ((w775528.w898529 x y _).1 le_rfl s)

private theorem w902799 {F G : w775528 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : w569116 M), c.w034975 Λ f = w560912.v777704 x → F x ≤ G x) (x : w775528 Λ M) : F x ≤ G x := by
  refine closure_minimal (s := {y | ∃ (f : ℕ) (c : w569116 M), c.w034975 Λ f = w560912.v777704 y})
    (fun y ⟨f, c, hc⟩ => h y f c hc) (isClosed_le hF hG) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔞, _, ha, _, hx, _⟩ := w775528.w575954 (Λ := Λ) x x (half_pos hε)
  exact ⟨_, ⟨f, w644337 𝔞 ha, w182860 𝔞 ha f⟩, hx.trans_lt (half_lt_self hε)⟩

theorem w414351 : w530770 (w560912.v777704 x) (w628217.w220534 Λ z) ≤ w775528.v748064 s z x := by
  refine w902799 (w491093.comp (w419934.prodMk continuous_const)) (w355054 s z) (fun y f c hc => ?_) x
  have := w939227 (Λ := Λ) c f s 0 z
  rwa [hc, w305512, w263436, w263436, w775528.w179061, zero_add, w044525] at this

theorem w845512 : w775528.v748064 s z x ≤ w530770 (w560912.v777704 (x.1 s)) z := by
  refine w902799 (w355054 s z)
    (w491093.comp ((w644750 s).prodMk continuous_const)) (fun y f c hc => ?_) x
  have e : w628217.v892529 (w560912.v777704 y) s = w560912.v777704 (y.1 s) := w560912.w051598 _ _ _ y
  have := w863565 (Λ := Λ) c f s z
  rwa [hc, w263436, e, w044525] at this

theorem w228306 : w775528.v748064 s z x - w775528.v748064 s z' x ≤ dist z z' * w225675 (w560912.v777704 x) := by
  refine w902799 ((w355054 s z).sub (w355054 s z')) (continuous_const.mul (w419934.dist continuous_const))
    (fun y f c hc => ?_) x
  have := w897957 (Λ := Λ) c f s z z'
  rwa [hc, w263436, w263436] at this
end Density

theorem w792600 : Continuous fun z : M.F => w775528.v748064 s z x :=
  (LipschitzWith.of_le_add_mul' (w225675 (w560912.v777704 x)) fun z z' => by
    linarith [w228306 s z z' x]).continuous

theorem w307784 : Measurable fun a => w775528.v748064 s z (ξ.step a) := by
  have up : Monotone fun x : w775528 Λ M => w775528.v748064 s z x - w775528.v748064 s (z ⊓ 0) x := fun y x h => by
    have := w775528.w499933 s h (z := z ⊓ 0) (z' := z) fun _ => inf_le_left
    linarith
  have down : Antitone fun x : w775528 Λ M => w775528.v748064 s (z ⊓ 0) x := fun y x h => by
    have := w775528.w499933 s h (z := z ⊓ 0) (z' := 0) fun _ => inf_le_right
    rw [w775528.w179061, w775528.w179061] at this
    linarith
  have := (Monotone.comp_antitone up ξ.anti).measurable.add (Antitone.comp down ξ.anti).measurable
  simpa [Function.comp_def, Pi.add_def] using this

private theorem w895315 {z₁ z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |w560912.w965619 (w775528.v748064 s z) ξ a| ≤ |w560912.w965619 (w775528.v748064 s z₁) ξ a| + |w560912.w965619 (w775528.v748064 s z₂) ξ a| := by
  refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  rcases le_or_gt a 0 with ha | ha
  · have k₁ := w775528.w499933 s (le_top : ξ.step a ≤ ⊤) h₁
    have k₂ := w775528.w499933 s (le_top : ξ.step a ≤ ⊤) h₂
    simp only [w560912.w965619, ha, ↓reduceIte] at k₁ k₂ ⊢
    rw [max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · have k₁ := w775528.w499933 s (bot_le : ⊥ ≤ ξ.step a) h₁
    have k₂ := w775528.w499933 s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [w560912.w965619, ha.not_ge, ↓reduceIte, w253695] at k₁ k₂ ⊢
    exact abs_le_max_abs_abs (by linarith) (by linarith)

theorem w776798 : Integrable (w560912.w965619 (w775528.v748064 s z) ξ) := by
  refine w560912.w091869 (lo := fun a => w530770 (w560912.v777704 (ξ.step a)) (w628217.w220534 Λ z))
    (hi := fun a => w530770 (w560912.v777704 ((ξ.v892529 s).step a)) z) (w307784 ξ s z) ?_ ?_
    fun a => ⟨w414351 s z _, w845512 s z _⟩
  · simpa only [show (w628217.w220534 Λ z).v463997 = z.v463997 from w560912.w274516 _ _ _ _, w391850] using w560912.w527455 ξ (w628217.w220534 Λ z)
  · simpa only [w391850] using w560912.w527455 (ξ.v892529 s) z

theorem w499987 : Tendsto (fun A : ℝ≥0 => w628217.v748064 s (z.v311397 A) ξ) atTop (𝓝 (w628217.v748064 s z ξ)) := by
  have e : ∀ w : M.F, w628217.v748064 s w ξ = ∫ a, w560912.w965619 (w775528.v748064 s w) ξ a :=
    fun w => w560912.w424210 (w776798 ξ s w)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a => |w560912.w965619 (w775528.v748064 s (z ⊓ 0)) ξ a| + |w560912.w965619 (w775528.v748064 s (z ⊔ 0)) ξ a|)
    (.of_forall fun A => (w776798 ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => ?_)
    ((w776798 ξ s _).abs.add (w776798 ξ s _).abs) (.of_forall fun a => ?_)
  · rw [Real.norm_eq_abs]
    exact w895315 ξ s _ (w560912.w980089 A z).1 (w560912.w980089 A z).2 a
  · have c := fun x : w775528 Λ M => ((w792600 s x).tendsto z).comp (w560912.w805022 z)
    unfold w560912.w965619
    split_ifs
    · exact (c (ξ.step a)).sub (c ⊤)
    · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

private theorem w095898 {R : ℝ} (hz : z.v804745 R) (x y : w775528 Λ M) (h : y ≤ x) :
    |w775528.v748064 s z x - w775528.v748064 s z y| ≤ R * (val x - val y) := by
  have lo : ∀ a, (w560912.const (-R) : M.F).step a ≤ z.step a := fun a => by
    rw [w560912.w683294]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have hi : ∀ a, z.step a ≤ (w560912.const R : M.F).step a := fun a => by
    rw [w560912.w683294]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  have c : ∀ c : ℝ, w775528.v748064 s (w560912.const c : M.F) x - w775528.v748064 s (w560912.const c) y = c * (val x - val y) := fun c => by
    simp only [← w560912.w787464, w775528.w142629, w775528.w179061]
    ring
  have h₁ := w775528.w499933 s h lo
  have h₂ := w775528.w499933 s h hi
  rw [c] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem w318174 (A : ℝ≥0) : Continuous (w628217.v748064 s (z.v311397 A) : w628217 Λ M → ℝ) := by
  have w994276 : ∀ S T : w775528 Λ M, w775528.v748064 s (z.v311397 A) S - w775528.v748064 s (z.v311397 A) T ≤ A * v560712 S T :=
    w919496.w637229 (w095898 s _ (w560912.w750666 z A))
  refine (LipschitzWith.of_le_add_mul' (A * √(v296260 (w775528 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (w560912.w868714 A.2 w994276 (w776798 ξ s _) (w776798 η s _))

end w040767
end w904492
end w357961

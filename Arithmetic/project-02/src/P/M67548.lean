module

public import P.M02811
import P.M07387

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w194274
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => w143928.v254319 K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → w559729 M) (s : OnePoint K)

theorem w065515 {R : ℕ} (h : ∀ v, w327685 (y v) R) : w156399 p nd y s = w482941 nd y R s := by
  have w828684 : (Λ).Q 0 = 1 := by rw [w273043, pow_zero]
  rw [w765489 (p := p) (f := 0) (R := R) nd s (by simpa [w566519, w828684] using h), w086941, w828684, inv_one, one_smul,
    w143928.v833934]
  exact w911933 _ _ _ _ (.refl _) (fun v => w143928.v833934 _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w, rfl⟩).elim

theorem w998721 {w258507 : Fin k' ↪ OnePoint K} {y' : Fin k' → w559729 M} (e : Fin k ↪ Fin k') (hn : ∀ v, w258507 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : w156399 p w258507 y' s = w156399 p nd y s := by
  have level : w560285 Λ w258507 y' s = w560285 Λ nd y s := funext fun f => congrArg _ <|
    w911933 _ _ _ _ e (fun v => congrArg ((Λ).v485831 f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw, w903466.v171606]
  rw [w156399, level, w156399]

theorem w863084 (u : w559729 M) : ∑ v, w530770 (y v) u ≤ w530770 (w156399 p nd y s) u := by
  have cont : Continuous fun x : w559729 M => w530770 x u := w491093.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (w293448 p (y v)))
    ((cont.tendsto _).comp (w642089 p nd y s)) fun f => ?_
  simp only [Function.comp_apply, w501155, w560285, w086941, w126598, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (w816127 ..) (by positivity)

theorem w749305 : (w156399 p nd y s).v463997 = ∑ v, (y v).v463997 := by
  refine tendsto_nhds_unique ((w560912.w395044.tendsto _).comp (w642089 p nd y s))
    ((tendsto_finsetSum _ fun v _ => (w560912.w395044.tendsto _).comp (w293448 p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply, w501155, w560285, w086941, w560912.w064075, w122465, Finset.mul_sum]

theorem w634039 (s' : OnePoint K) : (w156399 p nd y s).v008408 = (w156399 p nd y s').v008408 :=
  w560912.w587381 (w642089 p nd y s) (w642089 p nd y s') fun f a => by
    simp only [w560285, w086941, w560912.w927538 (inv_ne_zero (w413064 Λ f))]
    exact w291985 ..

theorem w842468 (h : ∀ v, y v ≤ y' v) : w156399 p nd y s ≤ w156399 p nd y' s :=
  w560912.v826455.mem_of_tendsto ((w642089 p nd y s).prodMk_nhds (w642089 p nd y' s))
    (.of_forall fun _ => w560912.w798857 _ (w408949 _ _ _ _ _ fun v => w560912.w798857 _ (h v)))

theorem w922992 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) (q : Fin k → ℤ) :
    w156399 p nd (fun v => (w v).v933416 (q v / (Λ).Q f)) s = (w156399 p nd w s).v933416 (∑ v, q v / (Λ).Q f) := by
  have ne : ((Λ).Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (w413064 Λ f)
  have scale : ∀ v, (Λ).Q f • (w v).v933416 (q v / (Λ).Q f) = ((Λ).Q f • w v).v933416 (q v) := fun v => by
    rw [w560912.w139378 (w413064 Λ f), mul_div_cancel₀ _ ne]
  have w623496 : w566519 Λ f (fun v => (w v).v933416 (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [scale]
    exact ((h v).v933416 (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [w765489 nd s w623496, w765489 nd s h, w086941, w086941, w050561 _ (fun v => (Λ).Q f • w v) _ R _ _ q
    fun v => by rw [(w623496 v).w381057, (h v).w381057, scale], w560912.w139378 (inv_ne_zero (w413064 Λ f)),
    ← Finset.sum_div, NNReal.coe_inv, inv_mul_eq_div, Int.cast_sum]

private theorem w109570 (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have low : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)

theorem w411012 (c : Fin k → ℝ) :
    w156399 p nd (fun v => (y v).v933416 (c v)) s = (w156399 p nd y s).v933416 (∑ v, c v) := by
  have lim : ∀ v, Tendsto (fun f => (⌊c v * (Λ).Q f⌋ : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) := fun v =>
    (w109570 (c v)).comp (w831568 p)
  refine tendsto_nhds_unique
    (w751284 p nd s fun v => w560912.w701346 (w293448 p (y v)) (lim v))
    ((w560912.w701346 (w751284 p nd s fun v => w293448 p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (w922992 p nd s (w745067 Λ f y) _).symm

theorem w756913 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → w559729 M) : w156399 p nd y s = y 0 ⊞₂ y 1 := by
  refine tendsto_nhds_unique (w642089 p nd y s) (((w327532.tendsto (y 0, y 1)).comp
    ((w293448 p (y 0)).prodMk_nhds (w293448 p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply, w501155, w560285, w086941, w420739, w658576]

theorem w719874 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → w559729 M) : w156399 p nd y s = y 0 :=
  tendsto_nhds_unique (w642089 p nd y s) ((w293448 p (y 0)).congr fun f => by
    simp only [w501155, w560285, w086941, w865879])

theorem w913324 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → w559729 M) : w156399 p nd y s = 0 := by
  rw [w065515 p nd y s (R := 0) (fun v => v.elim0), w197120]

theorem w454840 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) (e : ℕ) :
    w156399 p (nd.trans (w444921 Λ e)) (fun v => (Λ).Q e • w v) ((Λ).v485831 e s) = (Λ).Q e • w156399 p nd w s := by
  have scale : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [← mul_smul, mul_comm, w634624]
  have w623496 : w566519 Λ f (fun v => (Λ).Q e • w v) (p ^ e * R) := fun v => scale v ▸ h.lift e v
  rw [w765489 _ _ w623496, w765489 nd s h, ← w475785 nd s h e, w086941, w086941, w634624, mul_inv, mul_smul, w893707,
    ← w391090]
  exact congrArg _ (w911933 _ _ _ _ (.refl _) (fun v => (w391090 Λ f e _).symm)
    (fun v => (scale v).trans (by rw [w634624])) fun w hw => (hw ⟨w, rfl⟩).elim)

theorem w978476 (e : ℕ) :
    w156399 p (nd.trans (w444921 Λ e)) (fun v => (Λ).Q e • y v) ((Λ).v485831 e s) = (Λ).Q e • w156399 p nd y s := by
  have cont : Continuous fun x : w559729 M => (Λ).Q e • x :=
    w903466.v984805.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (w751284 p _ _ fun v => (cont.tendsto _).comp (w293448 p (y v)))
    (((cont.tendsto _).comp (w751284 p nd s fun v => w293448 p (y v))).congr fun f =>
      (w454840 p nd s (w745067 Λ f y) e).symm)

omit [Infinite K] in
theorem w316358 (f : ℕ) : (Λ).v485831 f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := by
  rw [w143928.v485831, RingHom.coe_pow]
  rfl

theorem w884399 [DecidableEq K] (γ : GL (Fin 2) K) {w258507 : Fin k ↪ OnePoint K} (h : ∀ v, w258507 v = γ • nd v) :
    w156399 p w258507 y (γ • s) = w156399 p nd y s := by
  have level : w560285 Λ w258507 y (γ • s) = w560285 Λ nd y s := funext fun f => by
    have root : ∀ t, (Λ).v485831 f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).v485831 f t := fun t => by
      rw [w316358, OnePoint.map_smul]
    rw [w560285, w560285, w086941, w086941, root, w239434 (nd.trans (w444921 Λ f)) _ _ _ _
      fun v => (congrArg ((Λ).v485831 f) (h v)).trans (root _)]
  rw [w156399, level, w156399]

theorem w556488 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) :
    w156399 p nd (fun v => w322504.w842033 φ hφ (y v)) s = w322504.w842033 φ hφ (w156399 p nd y s) := by
  refine tendsto_nhds_unique (w642089 p nd _ s)
    ((((w322504.w483992 φ hφ).continuous.tendsto _).comp (w642089 p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply, w560285, w086941, w322504.w919229, ← w719323]

end w357961.w080701.w194274

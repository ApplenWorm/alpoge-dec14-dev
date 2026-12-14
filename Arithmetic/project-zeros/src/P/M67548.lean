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

private theorem w667285 (f : ℕ) : w560285 Λ nd y s f =
    ((Λ).Q f)⁻¹ • w482941 (nd.trans (w444921 Λ f)) (fun v => (Λ).Q f • y v) (f * (Λ).q ^ f) ((Λ).v485831 f s) := rfl

private theorem w660808 {x : w559729 M} (h : Tendsto (w560285 Λ nd y s) atTop (𝓝 x)) : w156399 p nd y s = x :=
  tendsto_nhds_unique (w642089 p nd y s) h

theorem w065515 {R : ℕ} (h : ∀ v, w327685 (y v) R) : w156399 p nd y s = w482941 nd y R s := by
  have hQ : (Λ).Q 0 = 1 := by simp [w143928.Q]
  have hr : ∀ t, (Λ).v485831 0 t = t := fun t => by simp [w143928.v485831]
  rw [w765489 nd s (f := 0) fun v => by rw [hQ, one_smul]; exact h v]
  simp only [w086941, hQ, hr, inv_one, one_smul, show nd.trans (w444921 Λ 0) = nd from Function.Embedding.ext fun v => hr _]

theorem w998721 {w258507 : Fin k' ↪ OnePoint K} {y' : Fin k' → w559729 M} (e : Fin k ↪ Fin k') (hn : ∀ v, w258507 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : w156399 p w258507 y' s = w156399 p nd y s := by
  refine w660808 p w258507 y' s ((w642089 p nd y s).congr fun f => ?_)
  rw [w667285, w667285, w911933 (nd.trans (w444921 Λ f)) (fun v => (Λ).Q f • y v) _ _ e
    (y' := fun v => (Λ).Q f • y' v) (fun v => by simp [hn]) (fun v => by simp [hy]) fun w hw => by simp [h0 w hw]]

theorem w863084 (u : w559729 M) : ∑ v, w530770 (y v) u ≤ w530770 (w156399 p nd y s) u := by
  have hip : ∀ {x : ℕ → w559729 M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => w530770 (x f) u) atTop (𝓝 (w530770 x₀ u)) :=
    fun {_ x₀} hx => by
      simpa only [Function.comp_def] using ((w903466.w491093 (X := w559729 M)).tendsto (x₀, u)).comp
        (hx.prodMk_nhds tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => hip (w293448 p (y v)))
    (hip (w642089 p nd y s)) fun f => ?_
  simp only [w667285, w501155, w126598, ← Finset.mul_sum]
  gcongr
  exact w816127 _ _ _ _ u

theorem w749305 : (w156399 p nd y s).v463997 = ∑ v, (y v).v463997 := by
  refine tendsto_nhds_unique ((w560912.w395044.tendsto _).comp (w642089 p nd y s)) ?_
  refine (tendsto_finsetSum _ fun v _ => (w560912.w395044.tendsto _).comp (w293448 p (y v))).congr fun f => ?_
  simp only [Function.comp_apply, w667285, w501155, w560912.w064075, w122465, Finset.mul_sum]

theorem w634039 (s' : OnePoint K) : (w156399 p nd y s).v008408 = (w156399 p nd y s').v008408 :=
  w560912.w587381 (w642089 p nd y s) (w642089 p nd y s') fun f a => by
    rw [w667285, w667285, w560912.w927538 (inv_ne_zero (w413064 _ f)), w560912.w927538 (inv_ne_zero (w413064 _ f)),
      w291985]

theorem w842468 (h : ∀ v, y v ≤ y' v) : w156399 p nd y s ≤ w156399 p nd y' s :=
  w560912.v826455.mem_of_tendsto ((w642089 p nd y s).prodMk_nhds (w642089 p nd y' s)) <|
    .of_forall fun f => by
      simp only [Set.mem_ofPred_eq, w667285]
      exact w560912.w798857 _ (w408949 _ _ _ _ _ fun v => w560912.w798857 _ (h v))

omit [Infinite K] in
private theorem w492770 {x : w559729 M} {R R' : ℕ} (h : w327685 x R) (hR : R ≤ R') : w381057 R' x = x := by
  refine w560912.ext (funext fun a => ?_)
  simp only [w381057, w560912.w722726, w560912.w664324, NNReal.coe_natCast, sub_zero, div_one, one_mul, zero_add]
  rw [h.1 a]
  split_ifs with h1 h2
  · have : (R : ℝ) ≤ R' := mod_cast hR
    exact (top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith)))).symm
  · rfl
  · have : (R' : ℤ) < ⌈a⌉ := by exact_mod_cast not_le.1 h2
    exact (le_bot_iff.1 ((x.anti (by exact_mod_cast (by omega : (R : ℤ) + 1 ≤ ⌈a⌉))).trans h.2.2.le)).symm

omit [Infinite K] in
private theorem w626882 {x : w559729 M} {R R' : ℕ} (h : w327685 x R) (q : ℤ) (hR : R + q.natAbs ≤ R') :
    w327685 (x.v933416 q) R' := by
  have hq : (R : ℝ) + |(q : ℝ)| ≤ R' := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hR
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [w560912.w328518]
  · rw [h.1, Int.ceil_sub_intCast, Int.cast_sub]
  · exact top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith [neg_abs_le (q : ℝ)])))
  · exact le_bot_iff.1 ((x.anti (by linarith [le_abs_self (q : ℝ)])).trans h.2.2.le)

theorem w922992 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) (q : Fin k → ℤ) :
    w156399 p nd (fun v => (w v).v933416 (q v / (Λ).Q f)) s = (w156399 p nd w s).v933416 (∑ v, q v / (Λ).Q f) := by
  have hQ := w413064 Λ f
  have sh : ∀ v, (Λ).Q f • (w v).v933416 (q v / (Λ).Q f) = ((Λ).Q f • w v).v933416 (q v) := fun v => by
    rw [w560912.w139378 hQ, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hQ)]
  have hl : ∀ v, w327685 ((Λ).Q f • (w v).v933416 (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [sh]
    exact w626882 (h v) _
      (by simpa using Finset.single_le_sum (fun v _ => (q v).natAbs.zero_le) (Finset.mem_univ v))
  have key := w050561 (nd.trans (w444921 Λ f)) (fun v => (Λ).Q f • w v)
    (fun v => (Λ).Q f • (w v).v933416 (q v / (Λ).Q f)) R _ ((Λ).v485831 f s) q fun v => by
      rw [w492770 (h v) le_rfl, w492770 (hl v) le_rfl, sh]
  rw [w765489 nd s h, w765489 nd s (w := fun v => (w v).v933416 _) hl, w086941, w086941, key,
    w560912.w139378 (inv_ne_zero hQ)]
  simp [Finset.mul_sum, div_eq_inv_mul]

private theorem w109570 (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have A : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_atTop_zero (a := c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' A tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    linarith [Int.sub_one_lt_floor (c * x)]
  · rw [div_le_iff₀ hx]
    exact Int.floor_le _

theorem w411012 (c : Fin k → ℝ) :
    w156399 p nd (fun v => (y v).v933416 (c v)) s = (w156399 p nd y s).v933416 (∑ v, c v) := by
  have hc : ∀ v, Tendsto (fun f => ((⌊c v * (Λ).Q f⌋ : ℤ) : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) :=
    fun v => (w109570 (c v)).comp (w831568 p)
  refine tendsto_nhds_unique (w751284 p nd s fun v => w560912.w701346 (w293448 p (y v)) (hc v)) ?_
  refine (w560912.w701346 (w751284 p nd s fun v => w293448 p (y v))
    (tendsto_finsetSum _ fun v _ => hc v)).congr fun f => ?_
  exact (w922992 p nd s (w745067 _ f y) _).symm

theorem w756913 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → w559729 M) : w156399 p nd y s = y 0 ⊞₂ y 1 :=
  w660808 p nd y s <| ((w327532.tendsto _).comp
    ((w293448 p (y 0)).prodMk_nhds (w293448 p (y 1)))).congr fun f => by
      simp only [Function.comp_apply, w667285, w420739, w658576, w501155]

theorem w719874 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → w559729 M) : w156399 p nd y s = y 0 :=
  w660808 p nd y s <| (w293448 p (y 0)).congr fun f => by rw [w667285, w865879]; rfl

theorem w913324 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → w559729 M) : w156399 p nd y s = 0 :=
  w660808 p nd y s <| tendsto_const_nhds.congr fun f => by rw [w667285, w197120, w903466.v171606]

theorem w454840 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) (e : ℕ) :
    w156399 p (nd.trans (w444921 Λ e)) (fun v => (Λ).Q e • w v) ((Λ).v485831 e s) = (Λ).Q e • w156399 p nd w s := by
  have hQ : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [smul_smul, w634624, mul_comm]
  have hnd : (nd.trans (w444921 Λ e)).trans (w444921 Λ f) = nd.trans (w444921 Λ (f + e)) :=
    Function.Embedding.ext fun v => (w391090 _ f e _).symm
  rw [w765489 _ _ (R := p ^ e * R) fun v => by rw [hQ]; exact h.lift e v, w765489 nd s h,
    ← w475785 nd s h e]
  simp only [w086941, hQ, hnd, ← w391090, smul_smul, w634624, mul_inv, ← mul_assoc, mul_inv_cancel₀ (w413064 _ e), one_mul]

theorem w978476 (e : ℕ) :
    w156399 p (nd.trans (w444921 Λ e)) (fun v => (Λ).Q e • y v) ((Λ).v485831 e s) = (Λ).Q e • w156399 p nd y s := by
  have hs : ∀ {x : ℕ → w559729 M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => (Λ).Q e • x f) atTop (𝓝 ((Λ).Q e • x₀)) :=
    fun hx => (w903466.v984805.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx)
  refine tendsto_nhds_unique (w751284 p _ _ fun v => hs (w293448 p (y v))) ?_
  exact (hs (w751284 p nd s fun v => w293448 p (y v))).congr fun f =>
    (w454840 p nd s (w745067 _ f y) e).symm

omit [Infinite K] in
theorem w316358 (f : ℕ) : (Λ).v485831 f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := rfl

theorem w884399 [DecidableEq K] (γ : GL (Fin 2) K) {w258507 : Fin k ↪ OnePoint K} (h : ∀ v, w258507 v = γ • nd v) :
    w156399 p w258507 y (γ • s) = w156399 p nd y s := by
  have hr : ∀ f t, (Λ).v485831 f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).v485831 f t := fun f t => by
    rw [w316358, OnePoint.map_smul]
  refine w660808 p w258507 y (γ • s) ((w642089 p nd y s).congr fun f => ?_)
  rw [w667285, w667285, hr, w239434 (nd.trans (w444921 Λ f)) _ _ _ _ (w258507 := w258507.trans (w444921 Λ f)) fun v => by
    change (Λ).v485831 f (w258507 v) = _ • (Λ).v485831 f (nd v); rw [h, hr]]

theorem w556488 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) :
    w156399 p nd (fun v => w322504.w842033 φ hφ (y v)) s = w322504.w842033 φ hφ (w156399 p nd y s) :=
  w660808 p nd _ s <| ((w322504.w483992 φ hφ).continuous.tendsto _ |>.comp (w642089 p nd y s)).congr
    fun f => by simp only [Function.comp_apply, w667285, w322504.w919229, ← w719323]

end w357961.w080701.w194274

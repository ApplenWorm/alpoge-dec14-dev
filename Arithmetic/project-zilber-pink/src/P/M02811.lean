module
public import P.M65294

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w194274
open w903466 v767560 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

section w199009
variable (Λ : w143928 K)

theorem w413064 (f : ℕ) : Λ.Q f ≠ 0 := (Λ.w955518 f).ne'
theorem w634624 (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by
  simp only [w143928.Q, pow_add, Nat.cast_mul, mul_comm]
theorem w893707 (f : ℕ) (x : w559729 M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := smul_inv_smul₀ (w413064 Λ f) x
theorem w939873 (f : ℕ) (x : w559729 M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := inv_smul_smul₀ (w413064 Λ f) x

theorem w391090 (f e : ℕ) (s : OnePoint K) : Λ.v485831 (f + e) s = Λ.v485831 f (Λ.v485831 e s) := by
  simp [w143928.v485831, Function.iterate_add, OnePoint.map_comp]

theorem w629837 (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.v485831 (f + e) s) = Λ.v485831 f s := by
  rw [add_comm, w391090, w143928.w463702]

def w444921 (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.v485831 f, Function.LeftInverse.injective (Λ.w463702
    f)⟩

def w501155 (f : ℕ) (x : w559729 M) : w559729 M := (Λ.Q f)⁻¹ • w381057 (f * Λ.q ^ f) (Λ.Q f • x)

def w566519 (f : ℕ) (w : Fin k → w559729 M) (R : ℕ) : Prop := ∀ v, w327685 (Λ.Q f • w v) R

theorem w745067 (f : ℕ) (y : Fin k → w559729 M) : w566519 Λ f (fun v => w501155 Λ f (y v)) (f * Λ.q ^ f) := by
  intro v
  simpa only [w501155, w893707] using w179018 (f * Λ.q ^ f) (Λ.Q f • y v)

variable {Λ} in
theorem w566519.lift {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) (e : ℕ) : w566519 Λ (f + e) w (Λ.q ^
    e * R) := by
  intro v
  rw [w634624, mul_smul]
  exact (h v).smul (Λ.q ^ e)

theorem w324433 (f : ℕ) (x : w559729 M) : dist x (w501155 Λ f x) ≤ √M.v296260 / Λ.Q f + dist x (x.v311397 f) := by
  have hQ := w413064 Λ f
  have hc : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by rw [w143928.Q]; push_cast; ring
  rw [add_comm]
  refine (dist_triangle x (x.v311397 f) _).trans (add_le_add le_rfl ?_)
  rw [w501155, w381057, hc, w560912.w936414 hQ]
  nth_rw 1 [← inv_smul_smul₀ hQ (x.v311397 f)]
  rw [w903466.w889043, NNReal.coe_inv, div_eq_inv_mul]
  gcongr
  exact (w560912.w756577 one_pos _).trans_eq (one_mul _)

variable [Infinite K]

def w086941 (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → w559729 M) (R : ℕ) (s : OnePoint K) : w559729 M :=
  (Λ.Q f)⁻¹ • w482941 (nd.trans (w444921 Λ f)) (fun v => Λ.Q f • w v) R (Λ.v485831 f s)

def w560285 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (s : OnePoint K) (f : ℕ) : w559729 M :=
  w086941 Λ f nd y (f * Λ.q ^ f) s

theorem w206685 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (s : OnePoint K) (f : ℕ) :
    w560285 Λ nd y s f = w086941 Λ f nd (fun v => w501155 Λ f (y v)) (f * Λ.q ^ f) s := by
  simp only [w560285, w086941]
  rw [← w728175 _ _ _ _ (w996675 _ (fun v => Λ.Q f • w501155 Λ f (y v)) _) (w032860 _ _ _)]
  · rfl
  intro v
  simpa only [w996675, w501155, w893707] using (w179018 _ (Λ.Q f • y v)).w381057

variable {Λ} in
theorem w610203 {f R R' : ℕ} {w w' : Fin k → w559729 M} (h : w566519 Λ f w R) (h' : w566519 Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (w086941 Λ f nd w R s) (w086941 Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  simp only [w086941]
  rw [w903466.w889043, NNReal.coe_inv]
  grw [w280214]
  apply le_of_eq
  simp only [Finset.mul_sum, (h _).w381057, (h' _).w381057, w903466.w889043, ← mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (w413064 Λ f)), one_mul]
end w199009

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "Λ" => w143928.v254319 K p

omit [Infinite K] in
theorem w273043 (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := by
  simp [w143928.Q, w143928.v254319]

omit [Infinite K] in
theorem w831568 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simp only [w273043, NNReal.coe_pow, NNReal.coe_natCast]
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem w293448 (x : w559729 M) : Tendsto (fun f => w501155 Λ f x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => (dist_comm _ _).trans_le (w324433 _ f x)) ?_
  simpa using (tendsto_const_nhds (x := √M.v296260)).div_atTop (w831568 (K := K) p)
    |>.add (w560912.w829514 x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → w559729 M) (s : OnePoint K)
variable {p}

theorem w475785 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) (e : ℕ) :
    w086941 Λ (f + e) nd w (p ^ e * R) s = w086941 Λ f nd w R s := by
  have hQ : (Λ).Q e = (p : ℝ≥0) ^ e := w273043 p e
  simp only [w086941]
  rw [w323234 (p := p) (e := e) (nd := nd.trans (w444921 Λ f)) (y := fun v => (Λ).Q f • w v) (R := R)
      (w258507 := nd.trans (w444921 Λ (f + e))) (h := fun v => (w629837 _ f e (nd v)).symm),
    w629837, w634624, ← hQ, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (w413064 _ e),
    mul_one]
  intro v
  rw [(h v).w381057, w634624, mul_smul, hQ]
  exact_mod_cast ((h v).smul (p ^ e)).w381057

theorem w356553 {f f' R R' : ℕ} {w w' : Fin k → w559729 M} (h : w566519 Λ f w R) (h' : w566519 Λ f' w' R') :
    dist (w086941 Λ f nd w R s) (w086941 Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← w475785 nd s h f', ← w475785 nd s h' f, add_comm f' f]
  exact w610203 (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem w118944 (f f' : ℕ) :
    dist (w560285 Λ nd y s f) (w560285 Λ nd y' s f') ≤ ∑ v, dist (w501155 Λ f (y v)) (w501155 Λ f' (y' v)) := by
  rw [w206685, w206685]
  exact w356553 nd s (w745067 _ f y) (w745067 _ f' y')

theorem w747978 : CauchySeq (w560285 Λ nd y s) := by
  have hu := tendsto_finsetSum Finset.univ fun v _ =>
    tendsto_iff_dist_tendsto_zero.1 (w293448 p (y v))
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (a := ε / 2) (by simpa)))
  refine ⟨N, fun n hn => (w118944 nd y y s n N).trans_lt ?_⟩
  refine (Finset.sum_le_sum fun v _ => dist_triangle_right _ _ (y v)).trans_lt ?_
  rw [Finset.sum_add_distrib]
  linarith [hN n hn, hN N le_rfl]

variable (p) in
def w156399 : w559729 M :=
  haveI : Nonempty (w559729 M) := ⟨0⟩
  limUnder atTop (w560285 Λ nd y s)

variable (p) in
theorem w642089 : Tendsto (w560285 Λ nd y s) atTop (𝓝 (w156399 p nd y s)) :=
  (w747978 nd y s).tendsto_limUnder

theorem w726302 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) :
    dist (w156399 p nd y s) (w086941 Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) := by
  refine le_of_tendsto_of_tendsto' ((w642089 p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (w293448 p (y v)).dist tendsto_const_nhds) fun g => ?_
  rw [w206685]
  exact w356553 nd s (w745067 _ g y) h

theorem w765489 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w
    R) : w156399 p nd w s = w086941 Λ f nd w R s :=
  dist_le_zero.1 ((w726302 nd w s h).trans_eq (by simp))

variable (p)

theorem w996780 : dist (w156399 p nd y s) (w156399 p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((w642089 p nd y s).dist (w642089 p nd y' s))
    (tendsto_finsetSum _ fun v _ => (w293448 p (y v)).dist (w293448 p (y' v)))
    fun f => w118944 nd y y' s f f

theorem w751284 {α : Type*} {l : Filter α} {w : α → Fin k → w559729 M} {y : Fin k → w559729 M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => w156399 p nd (w n) s) l (𝓝 (w156399 p nd y
        s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => w996780 p nd (w n) y s) ?_
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end w357961.w080701.w194274

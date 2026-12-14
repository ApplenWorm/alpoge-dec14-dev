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
theorem w634624 (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by simp [w143928.Q, pow_add, mul_comm]
theorem w893707 (f : ℕ) (x : w559729 M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := by
  rw [← mul_smul, mul_inv_cancel₀ (w413064 Λ f), one_smul]
theorem w939873 (f : ℕ) (x : w559729 M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := by
  rw [← mul_smul, inv_mul_cancel₀ (w413064 Λ f), one_smul]

theorem w391090 (f e : ℕ) (s : OnePoint K) : Λ.v485831 (f + e) s = Λ.v485831 f (Λ.v485831 e s) := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_add_apply _ f e a)

theorem w629837 (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.v485831 (f + e) s) = Λ.v485831 f s := by
  rw [add_comm, w391090, Λ.w463702]

def w444921 (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.v485831 f, Function.LeftInverse.injective (Λ.w463702 f)⟩

def w501155 (f : ℕ) (x : w559729 M) : w559729 M := (Λ.Q f)⁻¹ • w381057 (f * Λ.q ^ f) (Λ.Q f • x)

def w566519 (f : ℕ) (w : Fin k → w559729 M) (R : ℕ) : Prop := ∀ v, w327685 (Λ.Q f • w v) R

theorem w745067 (f : ℕ) (y : Fin k → w559729 M) : w566519 Λ f (fun v => w501155 Λ f (y v)) (f * Λ.q ^ f) := fun v => by
  simp only [w501155, w893707]
  exact w179018 _ _

variable {Λ} in
theorem w566519.lift {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) (e : ℕ) : w566519 Λ (f + e) w (Λ.q ^ e * R) :=
  fun v => by
    rw [w634624, mul_smul]
    exact (h v).smul _

theorem w324433 (f : ℕ) (x : w559729 M) : dist x (w501155 Λ f x) ≤ √M.v296260 / Λ.Q f + dist x (x.v311397 f) := by
  have clip : (Λ.Q f • x).v311397 (f * Λ.q ^ f : ℕ) = Λ.Q f • x.v311397 f := by
    rw [← w560912.w936414 (w413064 Λ f), Nat.cast_mul, mul_comm]
    rfl
  have round : dist (x.v311397 f) (w501155 Λ f x) ≤ √M.v296260 / Λ.Q f := by
    rw [← w939873 Λ f (x.v311397 f), w501155, w903466.v039638, w381057, clip, NNReal.coe_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((w560912.w756577 one_pos _).trans_eq (one_mul _)) (by positivity)
  linarith [dist_triangle x (x.v311397 f) (w501155 Λ f x)]

variable [Infinite K]

def w086941 (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → w559729 M) (R : ℕ) (s : OnePoint K) : w559729 M :=
  (Λ.Q f)⁻¹ • w482941 (nd.trans (w444921 Λ f)) (fun v => Λ.Q f • w v) R (Λ.v485831 f s)

def w560285 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (s : OnePoint K) (f : ℕ) : w559729 M :=
  w086941 Λ f nd y (f * Λ.q ^ f) s

theorem w206685 (nd : Fin k ↪ OnePoint K) (y : Fin k → w559729 M) (s : OnePoint K) (f : ℕ) :
    w560285 Λ nd y s f = w086941 Λ f nd (fun v => w501155 Λ f (y v)) (f * Λ.q ^ f) s := by
  rw [w560285, w086941, w086941, w482941, w728175 _ _ _ _ _ (w032860 _ _ _) fun v => ?_]
  rw [w501155, w893707, (w179018 _ _).w381057]
  rfl

variable {Λ} in
theorem w610203 {f R R' : ℕ} {w w' : Fin k → w559729 M} (h : w566519 Λ f w R) (h' : w566519 Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (w086941 Λ f nd w R s) (w086941 Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [w086941, w086941, w903466.v039638]
  refine (mul_le_mul_of_nonneg_left (w280214 ..) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(h v).w381057, (h' v).w381057, ← w903466.v039638, w939873, w939873]
end w199009

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => w143928.v254319 K p

omit [Infinite K] in
theorem w273043 (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

omit [Infinite K] in
theorem w831568 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simpa only [w273043, NNReal.coe_pow, NNReal.coe_natCast] using
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem w293448 (x : w559729 M) : Tendsto (fun f => w501155 Λ f x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (w324433 Λ f x)) ?_)
  simpa using ((w831568 (K := K) p).const_div_atTop √M.v296260).add (w560912.w829514 x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → w559729 M) (s : OnePoint K)
variable {p}

theorem w475785 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) (e : ℕ) :
    w086941 Λ (f + e) nd w (p ^ e * R) s = w086941 Λ f nd w R s := by
  rw [w086941, w086941, w323234 (nd.trans (w444921 Λ f)) (fun v => (Λ).Q f • w v) _ R _ _ p e
    (w258507 := nd.trans (w444921 Λ (f + e))) (fun v => (w629837 Λ f e _).symm) fun v => ?_, w629837,
    ← w273043 (K := K), w634624, mul_inv_rev, mul_smul, w939873]
  rw [(h v).w381057, ← w273043 (K := K), ← mul_smul, ← w634624]
  exact (h.lift e v).w381057

theorem w356553 {f f' R R' : ℕ} {w w' : Fin k → w559729 M} (h : w566519 Λ f w R) (h' : w566519 Λ f' w' R') :
    dist (w086941 Λ f nd w R s) (w086941 Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← w475785 nd s h f', ← w475785 nd s h' f, add_comm f' f]
  exact w610203 (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem w118944 (f f' : ℕ) :
    dist (w560285 Λ nd y s f) (w560285 Λ nd y' s f') ≤ ∑ v, dist (w501155 Λ f (y v)) (w501155 Λ f' (y' v)) := by
  rw [w206685, w206685]
  exact w356553 nd s (w745067 Λ f y) (w745067 Λ f' y')

theorem w747978 : CauchySeq (w560285 Λ nd y s) := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => w118944 nd y y s n.1 n.2) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using tendsto_finsetSum Finset.univ fun v _ =>
    ((w293448 p (y v)).comp tendsto_fst).dist ((w293448 p (y v)).comp tendsto_snd)

variable (p) in
def w156399 : w559729 M :=
  haveI : Nonempty (w559729 M) := ⟨0⟩
  limUnder atTop (w560285 Λ nd y s)

variable (p) in
theorem w642089 : Tendsto (w560285 Λ nd y s) atTop (𝓝 (w156399 p nd y s)) :=
  haveI := w560912.v452909 (L := v885827 M)
  (w747978 nd y s).tendsto_limUnder

theorem w726302 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) :
    dist (w156399 p nd y s) (w086941 Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) :=
  le_of_tendsto_of_tendsto' ((w642089 p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (w293448 p (y v)).dist tendsto_const_nhds) fun n => by
      rw [w206685]
      exact w356553 nd s (w745067 Λ n y) h

theorem w765489 {f R : ℕ} {w : Fin k → w559729 M} (h : w566519 Λ f w R) : w156399 p nd w s = w086941 Λ f nd w R s :=
  dist_le_zero.1 (by simpa using w726302 nd w s h)

variable (p)

theorem w996780 : dist (w156399 p nd y s) (w156399 p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((w642089 p nd y s).dist (w642089 p nd y' s))
    (tendsto_finsetSum _ fun v _ => (w293448 p (y v)).dist (w293448 p (y' v))) fun n =>
      w118944 nd y y' s n n

theorem w751284 {α : Type*} {l : Filter α} {w : α → Fin k → w559729 M} {y : Fin k → w559729 M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => w156399 p nd (w n) s) l (𝓝 (w156399 p nd y s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => w996780 p nd _ y s) ?_)
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end w357961.w080701.w194274

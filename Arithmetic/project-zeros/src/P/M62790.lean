module
public import P.M30052
public import P.M18613
public import P.M81457
public import P.M99356
import P.M58294
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
namespace w065490
open w903466 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
omit [Infinite K] in
private theorem w676833 (f : ℕ) : (w143928.v254319 K p).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

theorem w881714 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : w560912.w880964 n n')
    (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (s : OnePoint K) : w530770 (w926984 p N z s) n' = ∑ v ∈ N, w530770 (z v) n' := by
  have hh := (hn.w584887 _).1 (w275538 p N z s hn hk)
  have hsum : ∑ v ∈ N, w530770 (z v) n' = -∑ v ∈ N, w530770 (z v) n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v w573381 => by linarith [(hn.w584887 _).1 (hk v w573381)]
  linarith [w269580 p N z s n, w269580 p N z s n']
theorem w682906 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : w560912.w880964 n n')
    (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    w225675 (w926984 p N z s ⊞₂ a • n') ^ 2 = w225675 (w926984 p N z s' ⊞₂ a • n') ^ 2 := by
  rw [w909958, w909958, w659468, w659468, w881714 hn hk,
    w881714 hn hk, w862496 p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]
private theorem w025470 {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (N : Finset ι) {F : (ι → X) → Y} (h : ∀ z z', dist (F z) (F z') ≤ ∑ v ∈ N, dist (z v) (z' v)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => h z z₀) ?_
  simpa using tendsto_finsetSum N fun v _ =>
    ((continuous_apply v).dist continuous_const).tendsto (f := fun z : ι → X => dist (z v) (z₀ v)) z₀
theorem w633491 {X : Type*} [MetricSpace X] [w903466 X] : Continuous fun x : X => w225675 x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2
theorem w693686 (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => v090231 p N z :=
  w025470 N fun z z' => (w518792 p N z).v591684 (w518792 p N z')
theorem w899967 (s : OnePoint K) : Continuous fun ξ : w250134 p M => ξ.v892529 s :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using w628217.w348189 ξ η s : LipschitzWith 1 fun ξ : w250134 p M => ξ.v892529 s).continuous
theorem w552884 (f : ℕ) (s : OnePoint K) (c : v174840 M) : Continuous fun ξ : w250134 p M => ξ.w467236 f s c :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using w628217.w316965 ξ η f s c : LipschitzWith 1 fun ξ : w250134 p M => ξ.w467236 f s c).continuous
theorem w602538 (N : Finset (OnePoint K)) (s : OnePoint K) : Continuous fun z : OnePoint K → M.F => w926984 p N z s :=
  w025470 N fun z z' => w228926 p N z z' s
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem w992637 [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => w252820 p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]
def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, w225675 (v090231 p (w977391 p K) (w786367 z₀ z j)) ^ 2 + ∑ a, ∑ b, w225675 (v090231 p (w977391 p K) (w159905 z a b)) ^ 2 -
    p * (w225675 z₀ ^ 2 + ∑ j, ∑ a, w225675 (z j a) ^ 2)
def w352859 (f : ℕ) (c : v174840 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (v090231 p (w977391 p K) (w786367 (((w143928.v254319 K p).Q f)⁻¹ • c.z) z j)).w467236 f OnePoint.infty c
def rhs (f : ℕ) (c : v174840 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  w225675 (w926984 p (w977391 p K) (w252820 p (w352859 f c z)) s ⊞₂ (p : ℝ≥0) • ((w143928.v254319 K p).Q f)⁻¹ • c.z') ^ 2
theorem v388857 (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => v090231 p (w977391 p K) (w786367 z₀ z j) := by
  refine (w693686 (p := p) _).comp (w992637
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim z₀ (z j)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact continuous_const
  | coe a => exact (continuous_apply a).comp (continuous_apply j)
theorem w332442 (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => v090231 p (w977391 p K) (w159905 z a b) := by
  refine (w693686 (p := p) _).comp (w992637
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim (z OnePoint.infty b) fun s : ZMod p => z s (a + s * b)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact (continuous_apply b).comp (continuous_apply _)
  | coe s => exact (continuous_apply (a + s * b)).comp (continuous_apply (s : OnePoint (ZMod p)))
theorem w286424 (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => w633491.comp (v388857 z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      w633491.comp (w332442 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun a _ => w633491.comp ((continuous_apply a).comp (continuous_apply j)))))
theorem w109893 (f : ℕ) (c : v174840 M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have hj (j : OnePoint (ZMod p)) : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => w352859 (K := K) f c z j :=
    (w552884 f OnePoint.infty c).comp (v388857 _ j)
  have hg : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => w926984 p (w977391 p K) (w252820 p (w352859 f c z)) s :=
    (w602538 _ s).comp (w992637 (y := w352859 f c) hj)
  have := (w633491 (X := w559729 M)).comp ((w327532 (X := w559729 M)).comp
    (hg.prodMk (continuous_const (y := (p : ℝ≥0) • ((w143928.v254319 K p).Q f)⁻¹ • c.z'))))
  exact this
theorem w825252 (f : ℕ) (c : v174840 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := w682906 (c.w224517.smul _) (fun _ _ => c.w224517.w305559 (w628217.w112733 _ _ _ _) _) _ s s'

section w510657
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, w327685 (y t) R) (e : ℕ)
include hy
theorem w567365 (s : OnePoint K) : w926984 p (w977391 p K) (w252820 p fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t) s =
    ((w143928.v254319 K p).Q e)⁻¹ • w674138 (w977391 p K) (w252820 p y) R (v485831 p e s) := by
  have hQ : (w143928.v254319 K p).Q e ≠ 0 := (w143928.w955518 _ e).ne'
  have h1 : w926984 p (w977391 p K) (fun v => (p : ℝ≥0) ^ e • w252820 p (fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t) v)
      (v485831 p e s) = (p : ℝ≥0) ^ e • w926984 p (w977391 p K) (w252820 p fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t) s :=
    w878228 p _ s Finset.univ e
  have h2 : (fun v => (p : ℝ≥0) ^ e • w252820 p (fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t) v) = w252820 p y := by
    funext v; simp only [w252820, smul_smul, ← w676833 (K := K) e, mul_inv_cancel₀ hQ, one_smul]
  rw [h2, w248261 p (w977391 p K) (w252820 p y) _ fun v _ => hy _] at h1
  rw [h1, ← w676833 (K := K) e, smul_smul, inv_mul_cancel₀ hQ, one_smul]
theorem w597542 : v090231 p (w977391 p K) (w252820 p fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t) =
    ((w143928.v254319 K p).Q e)⁻¹ • (w272594 (w977391 p K) (w252820 p y) R).v565840.w034975 (w143928.v254319 K p) e := by
  refine w628217.w028829 _ _ fun s => ?_
  rw [w865830, w628217.w407761, w569116.w209835, w567365 hy e s]
  rfl
theorem w575382 : w225675 (v090231 p (w977391 p K) (w252820 p fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t)) =
    ((w143928.v254319 K p).Q e)⁻¹ * w225675 (w674138 (w977391 p K) (w252820 p y) R OnePoint.infty) := by
  rw [w722065 p _ _ OnePoint.infty, w567365 hy e, w889675]
  rfl
end w510657
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w642825 (Λ : w143928 K) (i : ℕ) (x : M.F) : Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • Λ.Q i • x := by
  simp [w143928.Q, smul_smul, pow_succ, mul_comm]
omit [Algebra (ZMod p) K] in
theorem w013095 {Λ : w143928 K} (ξ : w628217 Λ M) (f : ℕ) (s : OnePoint K) (c : v174840 M) (i : ℕ) (c' : v174840 M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.w467236 (f + i) s c' = ξ.w467236 f s c := by
  induction i generalizing c' with
  | zero =>
    exact ξ.w535311 f s c c' 0 (by simp [hz, w143928.Q, w560912.w352774]) (by simp [hz', w143928.Q, w560912.w352774])
  | succ i ih =>
    rw [← add_assoc, ξ.w535311 (f + i + 1) s ((c.smul (Λ.q ^ i)).smul Λ.q) c' 0
      (by rw [hz, w642825, Int.cast_zero, w560912.w352774]; rfl)
      (by rw [hz', w642825, Int.cast_zero, neg_zero, w560912.w352774]; rfl),
      ξ.w964635, ih _ rfl rfl]
omit [Infinite K] [Algebra (ZMod p) K] in
private theorem w939873 (f i : ℕ) (x : M.F) :
    ((w143928.v254319 K p).Q f)⁻¹ • x = ((w143928.v254319 K p).Q (f + i))⁻¹ • (w143928.v254319 K p).Q i • x := by
  have hi : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [smul_smul, w676833, w676833, w676833, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hi, mul_one]
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem w335565 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    w786367 (t • z₀) (fun j a => t • z j a) j = w252820 p fun u => t • u.elim z₀ (z j) := by
  unfold w786367; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem w535266 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    w159905 (fun j a => t • z j a) a b = w252820 p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) := by
  unfold w159905; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w400336 (P : w209440 p M) (j t : OnePoint (ZMod p)) : w327685 (t.elim P.c.z (P.z j)) P.c.R := by
  cases t using OnePoint.rec <;> first | exact P.c.int | exact P.int j _
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w116335 (P : w209440 p M) (a b : ZMod p) (t : OnePoint (ZMod p)) :
    w327685 (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
  cases t using OnePoint.rec <;> exact P.int _ _
omit [Infinite K] in
private theorem w850291 {f i : ℕ} {c : v174840 M} {P : w209440 p M} (hz : P.c.z = (w143928.v254319 K p).Q i • c.z) (j) :
    w786367 (((w143928.v254319 K p).Q f)⁻¹ • c.z) (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • P.z j a) j =
      w252820 p fun u => ((w143928.v254319 K p).Q (f + i))⁻¹ • u.elim P.c.z (P.z j) := by
  rw [w939873 f i c.z, ← hz, w335565]
section w209440
variable {f i : ℕ} {c : v174840 M} {P : w209440 p M} (hz : P.c.z = (w143928.v254319 K p).Q i • c.z)
  (hz' : P.c.z' = (w143928.v254319 K p).Q i • c.z')
include hz in
theorem w650456 : lhs (((w143928.v254319 K p).Q f)⁻¹ • c.z) (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • P.z j a) =
    (((w143928.v254319 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, w225675 (P.w006783 j) ^ 2 + ∑ a, ∑ b, w225675 (P.w479898 a b) ^ 2 -
      p * (w225675 P.c.z ^ 2 + ∑ j, ∑ a, w225675 (P.z j a) ^ 2)) := by
  have hs (j : OnePoint (ZMod p)) : w225675 (v090231 p (w977391 p K) (w786367 (((w143928.v254319 K p).Q f)⁻¹ • c.z)
      (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • P.z j a) j)) = ((w143928.v254319 K p).Q (f + i))⁻¹ * w225675 (P.w006783 j) := by
    rw [w850291 hz j]; exact w575382 (w400336 P j) (f + i)
  have ho (a b : ZMod p) : w225675 (v090231 p (w977391 p K) (w159905 (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • P.z j a) a b)) =
      ((w143928.v254319 K p).Q (f + i))⁻¹ * w225675 (P.w479898 a b) := by
    rw [w535266]; exact w575382 (w116335 P a b) (f + i)
  have h0 : w225675 (((w143928.v254319 K p).Q f)⁻¹ • c.z) = ((w143928.v254319 K p).Q (f + i))⁻¹ * w225675 P.c.z := by
    rw [w939873 f i c.z, ← hz, w889675]
  unfold lhs
  simp only [hs, ho, h0, w889675, mul_pow, ← Finset.mul_sum]
  push_cast
  ring
include hz hz' in
theorem w589844 (j : OnePoint (ZMod p)) : w352859 f c (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • P.z j a) j =
    ((w143928.v254319 K p).Q (f + i))⁻¹ • P.H j := by
  unfold w352859; rw [w850291 hz j, w597542 (w400336 P j) (f + i),
    ← w013095 _ f OnePoint.infty c i P.c hz hz', w628217.w784212, w569116.w821609]; rfl
include hz hz' in
theorem w159867 (hH : ∀ j, w327685 (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((w143928.v254319 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * w225675 P.v821188 ^ 2 := by
  have hc : (p : ℝ≥0) • ((w143928.v254319 K p).Q f)⁻¹ • c.z' = ((w143928.v254319 K p).Q (f + i))⁻¹ • (p : ℝ≥0) • P.c.z' := by
    rw [w939873 f i c.z', ← hz', smul_smul, smul_smul, mul_comm]
  unfold rhs; rw [funext (w589844 (f := f) hz hz'), w567365 hH (f + i), hc, ← w658576, w889675, mul_pow]; rfl
end w209440

omit [Infinite K] [Algebra (ZMod p) K] in
theorem w385725 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((w143928.v254319 K p).Q (f + i))⁻¹ •
    w381057 (p ^ (f + i) * (A + i)) ((w143928.v254319 K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have hle (i : ℕ) : dist (((w143928.v254319 K p).Q (f + i))⁻¹ • w381057 (p ^ (f + i) * (A + i)) ((w143928.v254319 K p).Q (f + i) • x)) x
      ≤ ((w143928.v254319 K p).Q (f + i))⁻¹ * √(v296260 (v885827 M)) + dist (x.v311397 ((A : ℝ≥0) + i)) x := by
    have hQ : (w143928.v254319 K p).Q (f + i) ≠ 0 := (w143928.w955518 _ _).ne'
    have hR : ((p ^ (f + i) * (A + i) : ℕ) : ℝ≥0) = (w143928.v254319 K p).Q (f + i) * ((A : ℝ≥0) + i) := by
      rw [w676833]
      push_cast
      ring
    rw [w381057, hR, w560912.w936414 hQ]
    set q := (w143928.v254319 K p).Q (f + i)
    set w := x.v311397 ((A : ℝ≥0) + i)
    have hr : dist (q⁻¹ • (q • w).v189190 1 0 one_pos) w ≤ q⁻¹ * √(v296260 (v885827 M)) := calc
      _ = dist (q⁻¹ • (q • w).v189190 1 0 one_pos) (q⁻¹ • q • w) := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
      _ ≤ _ := by
        rw [w903466.v039638, dist_comm]
        gcongr
        exact (w560912.w756577 one_pos _).trans (one_mul _).le
    exact (dist_triangle _ w x).trans (by linarith)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have w717004 : Tendsto (fun i : ℕ => ((((w143928.v254319 K p).Q (f + i))⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [w676833, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_left i f) tendsto_id))
  have hc : Tendsto (fun i : ℕ => dist (x.v311397 ((A : ℝ≥0) + i)) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((w560912.w805022 x).comp
      (tendsto_atTop_mono (fun i => le_add_self) tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  simpa using (w717004.mul_const √(v296260 (v885827 M))).add hc
def approx (f : ℕ) (c : v174840 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : w209440 p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).w224517,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := w381057 (p ^ (f + i) * (c.R + i)) ((w143928.v254319 K p).Q (f + i) • z j a)
  int _ _ := w179018 _ _
theorem w047773 (count : ∀ P : w209440 p M, ∑ j, w225675 (P.w006783 j) ^ 2 + ∑ a, ∑ b, w225675 (P.w479898 a b) ^ 2 -
      p * (w225675 P.c.z ^ 2 + ∑ j, ∑ a, w225675 (P.z j a) ^ 2) ≤ w225675 P.v821188 ^ 2)
    (hH : ∀ (P : w209440 p M) j, w327685 (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : v174840 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((w143928.v254319 K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have hle (i : ℕ) : lhs (((w143928.v254319 K p).Q f)⁻¹ • c.z) (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • (approx f c z i).z j a)
      ≤ rhs f c (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) OnePoint.infty := by
    rw [w650456 (P := approx f c z i) rfl, w159867 rfl rfl (hH _)]; exact mul_le_mul_of_nonneg_left (count _) (by positivity)
  have hw : Tendsto (fun i j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => w385725 f c.R (z j a)
  rw [w825252 f c z s OnePoint.infty]; exact le_of_tendsto_of_tendsto' (((w286424 _).tendsto z).comp hw)
    (((w109893 f c OnePoint.infty).tendsto z).comp hw) hle
end w065490
end w357961.w080701

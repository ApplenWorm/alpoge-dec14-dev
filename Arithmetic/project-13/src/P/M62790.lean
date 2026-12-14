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

theorem w881714 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : w560912.w880964 n n')
    (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (s : OnePoint K) : w530770 (w926984 p N z s) n' = ∑ v ∈ N, w530770 (z v) n' := by
  have sum : ∑ v ∈ N, w530770 (z v) n + ∑ v ∈ N, w530770 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v w573381 => (hn.w584887 _).1 (hk v w573381)
  linarith [w269580 p N z s n, w269580 p N z s n', hn.w572674 (w926984 p N z s)]

theorem w682906 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : w560912.w880964 n n')
    (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    w225675 (w926984 p N z s ⊞₂ a • n') ^ 2 = w225675 (w926984 p N z s' ⊞₂ a • n') ^ 2 := by
  rw [w909958, w909958, w659468, w659468, w881714 hn hk, w881714 hn hk,
    w862496 p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]

theorem w633491 {X : Type*} [MetricSpace X] [w903466 X] : Continuous fun x : X => w225675 x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2

theorem w693686 (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => v090231 p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (w518792 p N z').v591684 (w518792 p N z)) ?_
  simpa using lim.tendsto z

theorem w899967 (s : OnePoint K) : Continuous fun ξ : w250134 p M => ξ.v892529 s :=
  (LipschitzWith.mk_one fun ξ η => w628217.w348189 ξ η s).continuous

theorem w552884 (f : ℕ) (s : OnePoint K) (c : v174840 M) : Continuous fun ξ : w250134 p M => ξ.w467236 f s c :=
  (LipschitzWith.mk_one fun ξ η => w628217.w316965 ξ η f s c).continuous

theorem w602538 (N : Finset (OnePoint K)) (s : OnePoint K) :
    Continuous fun z : OnePoint K → M.F => w926984 p N z s := by
  simp only [← w865830]
  exact (w899967 s).comp (w693686 N)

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
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => v090231 p (w977391 p K) (w786367 z₀ z j) :=
  (w693686 _).comp (w992637 fun t => by cases t; exacts [continuous_const, continuous_apply_apply _ _])

theorem w332442 (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => v090231 p (w977391 p K) (w159905 z a b) :=
  (w693686 _).comp (w992637 fun t => by cases t <;> exact continuous_apply_apply _ _)

theorem w286424 (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => w633491.comp (v388857 z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      w633491.comp (w332442 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      w633491.comp (continuous_apply_apply j a))))

theorem w109893 (f : ℕ) (c : v174840 M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have h : Continuous fun z => w926984 p (w977391 p K) (w252820 p (w352859 f c z)) s := (w602538 _ s).comp
    (w992637 fun j => (w552884 f _ c).comp (v388857 _ j))
  have box := w327532.comp
    (h.prodMk (continuous_const (y := (p : ℝ≥0) • ((w143928.v254319 K p).Q f)⁻¹ • c.z')))
  exact w633491.comp box

theorem w825252 (f : ℕ) (c : v174840 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := by
  simp only [rhs, smul_smul]
  exact w682906 c.w224517 (fun v _ => w628217.w112733 _ f _ c) _ s s'

section w510657
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, w327685 (y t) R) (e : ℕ)
include hy

theorem w567365 (s : OnePoint K) : w926984 p (w977391 p K) (w252820 p fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t) s =
    ((w143928.v254319 K p).Q e)⁻¹ • w674138 (w977391 p K) (w252820 p y) R (v485831 p e s) := by
  have hQ : (w143928.v254319 K p).Q e = (p : ℝ≥0) ^ e := Nat.cast_pow p e
  have ne := ((w143928.v254319 K p).w955518 e).ne'
  have fr := w878228 p (w252820 p fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ, w252820, smul_inv_smul₀ ne] at fr
  rw [← w248261 p _ (w252820 p y) _ fun v _ => hy _, eq_inv_smul_iff₀ ne]
  exact fr.symm

theorem w597542 : v090231 p (w977391 p K) (w252820 p fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t) =
    ((w143928.v254319 K p).Q e)⁻¹ • (w272594 (w977391 p K) (w252820 p y) R).v565840.w034975 (w143928.v254319 K p) e :=
  w628217.w028829 _ _ fun s => by rw [w865830, w567365 hy, w628217.w407761]; rfl

theorem w575382 : w225675 (v090231 p (w977391 p K) (w252820 p fun t => ((w143928.v254319 K p).Q e)⁻¹ • y t)) =
    ((w143928.v254319 K p).Q e)⁻¹ * w225675 (w674138 (w977391 p K) (w252820 p y) R OnePoint.infty) := by
  rw [w722065 p _ _ OnePoint.infty, w567365 hy, w889675]
  rfl
end w510657

omit [Algebra (ZMod p) K] in
theorem w013095 {Λ : w143928 K} (ξ : w628217 Λ M) (f : ℕ) (s : OnePoint K) (c : v174840 M) (i : ℕ) (c' : v174840 M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.w467236 (f + i) s c' = ξ.w467236 f s c := by
  induction i generalizing c' with
  | zero => exact ξ.w535311 f s c c' 0 (by simpa [w143928.Q] using hz) (by simpa [w143928.Q] using hz')
  | succ i ih =>
    have step : ∀ x : M.F, Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • ((Λ.q ^ i : ℕ) : ℝ≥0) • x := fun x => by
      rw [smul_smul, w143928.Q, pow_succ', Nat.cast_mul]
    rw [← ih (c.smul (Λ.q ^ i)) rfl rfl, ← ξ.w964635 (f + i)]
    refine ξ.w535311 _ s _ c' 0 ?_ ?_
    · simpa [v174840.smul, step] using hz
    · simpa [v174840.smul, step] using hz'

section w209440
variable {f i : ℕ} {c : v174840 M} {P : w209440 p M} (hz : P.c.z = (w143928.v254319 K p).Q i • c.z)
  (hz' : P.c.z' = (w143928.v254319 K p).Q i • c.z')

omit [Infinite K] [Algebra (ZMod p) K] in
private theorem w939873 (f i : ℕ) (x : M.F) :
    ((w143928.v254319 K p).Q f)⁻¹ • x = ((w143928.v254319 K p).Q (f + i))⁻¹ • (w143928.v254319 K p).Q i • x := by
  rw [smul_smul, show (w143928.v254319 K p).Q (f + i) = (w143928.v254319 K p).Q f * (w143928.v254319 K p).Q i by
    simp [w143928.Q, pow_add], mul_inv, inv_mul_cancel_right₀ ((w143928.v254319 K p).w955518 i).ne']

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem w335565 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    w786367 (t • z₀) (fun j a => t • z j a) j = w252820 p fun u => t • u.elim z₀ (z j) :=
  congrArg (w252820 p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem w535266 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    w159905 (fun j a => t • z j a) a b = w252820 p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) :=
  congrArg (w252820 p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w400336 (P : w209440 p M) (j t : OnePoint (ZMod p)) : w327685 (t.elim P.c.z (P.z j)) P.c.R := by
  cases t
  exacts [P.c.int, P.int j _]

include hz in
theorem w650456 : lhs (((w143928.v254319 K p).Q f)⁻¹ • c.z) (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • P.z j a) =
    (((w143928.v254319 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, w225675 (P.w006783 j) ^ 2 + ∑ a, ∑ b, w225675 (P.w479898 a b) ^ 2 -
      p * (w225675 P.c.z ^ 2 + ∑ j, ∑ a, w225675 (P.z j a) ^ 2)) := by
  have star := fun j => (congrArg (w225675 <| v090231 p (w977391 p K) ·) (w335565 _ P.c.z P.z j)).trans
    (w575382 (w400336 P j) (f + i))
  have off := fun a b => (congrArg (w225675 <| v090231 p (w977391 p K) ·) (w535266 _ P.z a b)).trans
    (w575382 (R := P.c.R) (fun t => by cases t <;> exact P.int _ _) (f + i))
  rw [w939873 f i, ← hz, lhs]
  simp only [star, off, w889675, mul_pow, ← Finset.mul_sum, w209440.w006783, w209440.w479898]
  simp only [w786367, w159905, NNReal.coe_inv]
  ring

include hz hz' in
theorem w589844 (j : OnePoint (ZMod p)) : w352859 f c (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • P.z j a) j =
    ((w143928.v254319 K p).Q (f + i))⁻¹ • P.H j := by
  rw [w352859, w939873 f i, ← hz, w335565, w597542 (w400336 P j), w628217.w784212,
    ← w013095 _ f _ c i P.c hz hz', w569116.w821609]
  rfl

include hz hz' in
theorem w159867 (hH : ∀ j, w327685 (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((w143928.v254319 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * w225675 P.v821188 ^ 2 := by
  rw [rhs, funext (w589844 hz hz'), w567365 hH, w939873 f i, ← hz', smul_comm, ← w658576, w889675, mul_pow]
  rfl
end w209440

omit [Infinite K] [Algebra (ZMod p) K] in
theorem w385725 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((w143928.v254319 K p).Q (f + i))⁻¹ •
    w381057 (p ^ (f + i) * (A + i)) ((w143928.v254319 K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have clip : Tendsto (fun i : ℕ => dist x (x.v311397 (A + i : ℕ))) atTop (𝓝 0) :=
    (w560912.w829514 x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have w484530 : Tendsto (fun i : ℕ => ((p : ℝ) ^ (f + i))⁻¹ * √M.v296260) atTop (𝓝 0) := by
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.v296260
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using w484530.add clip))
  have ne := ((w143928.v254319 K p).w955518 (f + i)).ne'
  have round := w560912.w756577 (θ := 0) one_pos ((w143928.v254319 K p).Q (f + i) • x.v311397 (A + i : ℕ))
  refine (dist_triangle _ (x.v311397 (A + i : ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [w381057, Nat.cast_mul, show ((p ^ (f + i) : ℕ) : ℝ≥0) = (w143928.v254319 K p).Q (f + i) from rfl, w560912.w936414 ne,
    ← inv_smul_smul₀ ne (x.v311397 (A + i : ℕ)), w903466.v039638, inv_smul_smul₀ ne, dist_comm]
  simp only [w143928.Q, w143928.v254319, NNReal.coe_inv, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)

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
  have lim : Tendsto (fun i j a => ((w143928.v254319 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => w385725 f c.R (z j a)
  rw [w825252 f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((w286424 _).tendsto z).comp lim)
    (((w109893 f c _).tendsto z).comp lim) fun i => ?_
  refine ((w650456 (P := approx f c z i) rfl).trans_le ?_).trans_eq (w159867 rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

end w065490
end w357961.w080701

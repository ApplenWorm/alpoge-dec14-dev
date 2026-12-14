module

public import P.M76271
public import P.M17947

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w632416.w789939 {L : Type*} [w694147 L] {x : w560912 L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  have fin : ((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, w305471⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.w945007 a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a - l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e : val (x.step s) = val (x.step a) := by
    by_contra ne
    exact w305471 ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (w919496.w088851 (x.anti lt.le) e.le).symm

private theorem w699133 {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  have lim : Tendsto (fun δ : ℝ => b + C * δ) (𝓝[>] 0) (𝓝 (b + C * 0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)

namespace w569116

def v882595 (y : M.F) (hy : (Set.range y.step).Finite) : w569116 M where
  step a := w657597.const (y.step a)
  fin := (hy.image w657597.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (w657597.w079396 _).1
  anti _ _ h _ := w096462 fun _ => y.anti h
  left a := (w632416.w789939 hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (w560912.w408578 hy).low.imp fun _ => congrArg _
  high := (w560912.w408578 hy).high.imp fun _ => congrArg _

theorem w341912 (y : M.F) (hy) (p : K × K) : (v882595 y hy).v892529 p = y :=
  w560912.ext (funext fun _ => w657597.w166962 _ p)

theorem w330943 (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (v882595 y hy).w324956 g hg q = w768039 fun _ => y :=
  w560912.ext (funext fun _ => w657597.w494597 _ hg q)

variable (c : w569116 M)

theorem w693819 {p : K × K} (hp : p ≠ 0) : w225675 (c.v892529 p) = √(c.w772724 c) := by
  rw [← one_mul (c.w772724 c), (w947366 hp).w293801 (x := c.v892529 p) fun _ => rfl, Real.sqrt_sq (w603083 _)]

theorem w576217 (z z' : M.F) (s : OnePoint K) :
    w530770 z (c.v892529 (v749107 s)) - w530770 z' (c.v892529 (v749107 s)) ≤ √(c.w772724 c) * dist z z' := by
  rw [w044525 z, w044525 z', ← c.w693819 (w420380 s)]
  exact w000746 _ z z'

variable [Infinite K]

theorem w404221 (y : M.F) (hy) : Tendsto (fun s : OnePoint K => w530770 y (c.v892529 (v749107 s))) cofinite
    (𝓝 ((v882595 y hy).w772724 c)) := by
  simpa only [w341912] using (v882595 y hy).w347383 c

theorem w475410 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => w530770 z (c.v892529 (v749107 s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, w305471⟩ := z.w095859 (ε := ε / 4 / (√(c.w772724 c) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at w305471
  refine ⟨Metric.ball ((v882595 y hy).w772724 c) (ε / 2), ?_, fun u hu v w573381 =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu w573381).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.w404221 y hy) (ε / 4) (by positivity)] with s hs
  have h₁ := c.w576217 z y s
  have h₂ := c.w576217 y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]

theorem w047780 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => w530770 z (c.v892529 (v749107 s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ w530770 (c.w324956 g hg q) (w768039 fun _ => z) := by
  refine w699133 (C := q * √(c.w772724 c) + w225675 (c.w324956 g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, w305471⟩ := z.w095859 hδ
  have h₁ : r - (v882595 y hy).w772724 c ≤ √(c.w772724 c) * δ :=
    le_of_tendsto' (hr.sub (c.w404221 y hy)) fun s =>
      (c.w576217 z y s).trans (mul_le_mul_of_nonneg_left w305471.le (Real.sqrt_nonneg _))
  have h₂ := (w232871 hg q).w732410 (c := v882595 y hy) (c' := c) (x := (v882595 y hy).w324956 g hg q)
    (y := c.w324956 g hg q) (fun _ => rfl) fun _ => rfl
  rw [w330943, w044525] at h₂
  have sum : dist (w768039 fun _ : Fin q => y) (w768039 fun _ => z) ≤ √q * δ := by
    rw [← Real.sqrt_sq dist_nonneg, w758528, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left w305471.le (Real.sqrt_nonneg _)
  have h₃ := (w000746 (c.w324956 g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (w603083 _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith

end w569116
end w904492
end w357961

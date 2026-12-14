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
  obtain ⟨b, hb, hba⟩ := w560912.w013470 hx a
  refine ⟨a - b, sub_pos.2 hb, fun s hs => le_antisymm ?_ (x.anti hs.2)⟩
  rw [← hba]
  exact x.anti (by linarith [hs.1])

private theorem w699133 {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (h (ε / (|C| + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

omit [Field K] in
private theorem w474539 [Infinite K] : (cofinite : Filter (OnePoint K)).NeBot := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ (OnePoint.coe_injective (X := K))
  infer_instance

namespace w569116

def v882595 (y : M.F) (hy : (Set.range y.step).Finite) : w569116 M where
  step a := w657597.const (y.step a)
  fin := (hy.image w657597.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (w657597.w079396 _).1
  anti _ _ h _ := w096462 fun _ => y.anti h
  left a := (w632416.w789939 hy a).imp fun _ h => h.imp_right fun h s hs => by rw [h s hs]
  low := (w560912.w508773 hy).elim fun R hR => ⟨-(R : ℝ), by rw [hR.low _ le_rfl]⟩
  high := (w560912.w508773 hy).elim fun R hR => ⟨(R : ℝ) + 1, by rw [hR.high _ (by linarith)]⟩

theorem w341912 (y : M.F) (hy) (p : K × K) : (v882595 y hy).v892529 p = y :=
  w560912.ext <| funext fun a => (w023178.w120855 _ a).trans (w657597.w166962 _ _)

theorem w330943 (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (v882595 y hy).w324956 g hg q = w768039 fun _ => y :=
  w560912.ext <| funext fun a =>
    (w023178.w120855 _ a).trans ((w657597.w494597 _ hg q).trans (w023178.w120855 (w333347 _) a).symm)

variable (c : w569116 M)

theorem w693819 {p : K × K} (hp : p ≠ 0) : w225675 (c.v892529 p) = √(c.w772724 c) := by
  have h := (w947366 (M := M) hp).w293801 (c := c) (x := c.v892529 p) fun a => by
    rw [w569116.v892529, w023178.w120855]
  rw [← one_mul (c.w772724 c), h, Real.sqrt_sq (w603083 _)]

theorem w576217 (z z' : M.F) (s : OnePoint K) :
    w530770 z (c.v892529 (v749107 s)) - w530770 z' (c.v892529 (v749107 s)) ≤ √(c.w772724 c) * dist z z' := by
  rw [w044525 z, w044525 z', ← c.w693819 (w420380 s)]
  exact w000746 _ _ _

variable [Infinite K]

theorem w404221 (y : M.F) (hy) : Tendsto (fun s : OnePoint K => w530770 y (c.v892529 (v749107 s))) cofinite
    (𝓝 ((v882595 y hy).w772724 c)) :=
  (w569116.w347383 (v882595 y hy) c).congr fun s => by rw [w341912]

theorem w475410 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => w530770 z (c.v892529 (v749107 s))) cofinite (𝓝 r) := by
  have := w474539 (K := K)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  have hC : 0 < √(c.w772724 c) + 1 := by positivity
  obtain ⟨y, -, hy, -, d⟩ := w560912.w020530 z (div_pos (div_pos hε four_pos) hC)
  rw [lt_div_iff₀ hC] at d
  have close : ∀ s, |w530770 z (c.v892529 (v749107 s)) - w530770 y (c.v892529 (v749107 s))| < ε / 4 := fun s =>
    (abs_sub_le_iff.2 ⟨c.w576217 z y s, dist_comm z y ▸ c.w576217 y z s⟩).trans_lt
      (by nlinarith [dist_nonneg (x := z) (y := y), Real.sqrt_nonneg (c.w772724 c)])
  refine ⟨_, image_mem_map ((c.w404221 y hy).eventually
    (Metric.ball_mem_nhds _ (div_pos hε four_pos))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hs hs'
  have h₁ := close s
  have h₂ := close s'
  show |w530770 z (c.v892529 (v749107 s)) - w530770 z (c.v892529 (v749107 s'))| < ε
  rw [abs_lt] at h₁ h₂ hs hs' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hs.1, hs.2, hs'.1, hs'.2]

theorem w047780 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => w530770 z (c.v892529 (v749107 s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ w530770 (c.w324956 g hg q) (w768039 fun _ => z) := by
  have := w474539 (K := K)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hC : 0 ≤ (q : ℝ) * √(c.w772724 c) + w225675 (c.w324956 g hg q) * √q :=
    add_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (mul_nonneg (w603083 _) (Real.sqrt_nonneg _))
  refine w699133 (C := (q : ℝ) * √(c.w772724 c) + w225675 (c.w324956 g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, -, hy, -, d⟩ := w560912.w020530 z hδ
  have e₀ := (w232871 hg q).w732410 (c := v882595 y hy) (c' := c)
    (x := w768039 fun _ : Fin q => y) (y := c.w324956 g hg q) (fun a => by rw [← w330943 y hy hg q, w569116.w324956, w023178.w120855])
    (fun a => by rw [w569116.w324956, w023178.w120855])
  rw [w044525] at e₀
  have e₁ := mul_le_mul_of_nonneg_left
    (le_of_tendsto' (hr.sub (c.w404221 y hy)) fun s => c.w576217 z y s) hq
  have w396367 : dist (w768039 fun _ : Fin q => y) (w768039 fun _ => z) = √q * dist z y := by
    rw [← Real.sqrt_sq dist_nonneg, w758528, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul hq, Real.sqrt_sq dist_nonneg, dist_comm]
  have e₂ := w000746 (c.w324956 g hg q) (w768039 fun _ : Fin q => y) (w768039 fun _ => z)
  rw [w396367] at e₂
  have e₃ := mul_le_mul_of_nonneg_left d.le hC
  nlinarith

end w569116
end w904492
end w357961

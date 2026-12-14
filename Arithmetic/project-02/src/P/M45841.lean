module

public import P.M62385
import P.M61121

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961.w803861
open v887503 w529494 w919496
variable {L : Type*} [Lattice L] [w529494 L]

theorem w949007 (s : ℝ) (a b : L) : v560712 (w529494.shift s a) (w529494.shift s b) = v560712 a b := by
  rw [w189959, w189959, w413175, w413175]

theorem w812591 (a a' b b' : L) : |rel a b - rel a' b'| ≤ v560712 a a' + v560712 b b' := by
  have h₁ := w668624 a a' b
  have h₂ := w668624 a' b' b
  have h₃ := w668624 a' a b'
  have h₄ := w668624 a b b'
  rw [w189959, w189959, abs_le]
  constructor <;> linarith [w858848 a a', w858848 a' a, w858848 b b', w858848 b' b]

private theorem w990673 {A : ℕ → v887503 L} {a : L} (lim : Tendsto (fun n => v560712 (A n).pt a) atTop (𝓝 0))
    (H : v887503 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (w529494.shift r a) + rel a (w529494.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (w529494.shift r a) + rel a (w529494.shift r H.pt)) ≤ c / 2 := by
  refine w051478 (f := fun n r => w282760 H (A n) r + w282760 (A n) H r)
    (fun n => (w119537 ..).add (w119537 ..))
    (fun n r => add_nonneg (w916921 ..) (w916921 ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [w375710] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, w282760, w445792, zero_add, w949007] using
      w812591 H.pt H.pt (w529494.shift r (A n).pt) (w529494.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, w282760, w445792, add_zero] using
      w812591 (A n).pt a (w529494.shift r H.pt) (w529494.shift r H.pt)

theorem w122291 {A : ℕ → v887503 L} {B : v887503 L} (lim : Tendsto (fun n => v560712 (A n).pt B.pt) atTop (𝓝 0))
    (H : v887503 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  have := (w990673 lim H hc).2
  rw [w375710]
  simp only [w282760]
  linarith

theorem w020558 {A : ℕ → v887503 L} {a : L} (lim : Tendsto (fun n => v560712 (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : v887503 L, B.pt = a := by
  have chain : ∀ s, 0 ≤ s → a ≤ w529494.shift s a := fun s hs =>
    w313745 (b := fun n => w529494.shift s (A n).pt) lim (by simpa only [w949007] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (w990673 lim o hc).1
  exact ⟨⟨a, chain, w744598 _ w944690 int fun r => le_add_of_nonneg_left (w858848 ..),
    w744598 _ chain int fun r => le_add_of_nonneg_right (w858848 ..)⟩, rfl⟩

theorem w748750 : CompleteSpace (v887503 L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have w257306 := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := w645728 (fun n => (A n).pt) fun ε hε => by
    have pos : 0 < √(rank L) + 1 := by positivity
    obtain ⟨k, hk⟩ := w257306 (ε / (√(rank L) + 1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (w836243 ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := w020558 lim (c := R ^ 2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := w257306 (ε / 2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := w122291 lim (A n) (c := (ε / 2) ^ 2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)

end w357961.w803861

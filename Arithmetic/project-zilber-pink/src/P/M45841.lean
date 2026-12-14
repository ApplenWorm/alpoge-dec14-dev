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
  simp only [w189959, w413175]

theorem w812591 (a a' b b' : L) : |rel a b - rel a' b'| ≤ v560712 a a' + v560712 b b' := by
  rw [w189959, w189959, abs_le]
  constructor <;> linarith [w668624 a a' b, w668624 a' b' b, w668624 a' a b',
    w668624 a b b', w858848 a a', w858848 a' a, w858848 b b', w858848 b' b]

private theorem w990673 {A : ℕ → v887503 L} {a : L}
    (lim : Tendsto (fun n => v560712 (A n).pt a) atTop (𝓝 0))
    (H : v887503 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (shift r a) + rel a (shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (shift r a) + rel a (shift r H.pt)) ≤ c / 2 := by
  have key : ∀ n r, ‖(v887503.w282760 H (A n) r + v887503.w282760 (A n) H r) -
      (rel H.pt (shift r a) + rel a (shift r H.pt))‖ ≤ 2 * v560712 (A n).pt a := fun n r => by
    have h1 := w812591 H.pt H.pt (shift r (A n).pt) (shift r a)
    have h2 := w812591 (A n).pt a (shift r H.pt) (shift r H.pt)
    simp only [w445792, w949007, zero_add, add_zero] at h1 h2
    rw [Real.norm_eq_abs, v887503.w282760, v887503.w282760, add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine w051478 (μ := volume.restrict (Ioi 0))
    (f := fun n r => v887503.w282760 H (A n) r + v887503.w282760 (A n) H r)
    (fun n => (v887503.w119537 _ _).add (v887503.w119537 _ _))
    (fun n r => add_nonneg (v887503.w916921 _ _ _) (v887503.w916921 _ _ _))
    (fun r => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (key · r) (by simpa using lim.const_mul 2)))
    (hc.mono fun n hn => ?_)
  rw [v887503.w375710] at hn
  linarith

theorem w122291 {A : ℕ → v887503 L} {B : v887503 L}
    (lim : Tendsto (fun n => v560712 (A n).pt B.pt) atTop (𝓝 0))
    (H : v887503 L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  simp only [v887503.w375710, v887503.w282760]
  linarith [(w990673 lim H hc).2]

theorem w020558 {A : ℕ → v887503 L} {a : L}
    (lim : Tendsto (fun n => v560712 (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : v887503 L, B.pt = a := by
  have ha : ∀ s, 0 ≤ s → a ≤ shift s a := fun s hs =>
    w919496.w313745 (a := fun n => (A n).pt) (b := fun n => shift s (A n).pt)
      lim (by simpa only [w949007] using lim) (Eventually.of_forall fun n => (A n).chain s hs)
  obtain ⟨hg, -⟩ := w990673 lim o hc
  refine ⟨⟨a, ha, ?_, ?_⟩, rfl⟩
  · exact v887503.w744598 a w529494.w944690 hg
      fun r => le_add_of_nonneg_left (w919496.w858848 _ _)
  · exact v887503.w744598 w529494.base ha hg
      fun r => le_add_of_nonneg_right (w919496.w858848 _ _)

theorem w748750 : CompleteSpace (v887503 L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨b, hb⟩ := w919496.w645728 (fun n => (u n).pt) fun ε hε => by
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hu (ε / (√(rank L) + 1)) (by positivity)
    refine ⟨k, fun m hm n hn => (v887503.w836243 _ _).trans_lt ?_⟩
    have := hk m hm n hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  obtain ⟨B, hB⟩ := w020558 (c := (dist o (u 0) + R) ^ 2) hb
    (Eventually.of_forall fun n => by
      gcongr
      linarith [dist_triangle o (u 0) (u n), hR 0 n])
  subst hB
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h := w122291 hb (u n) (c := (ε / 2) ^ 2)
    (eventually_atTop.2 ⟨M, fun m hm => by gcongr; exact (hM n hn m hm).le⟩)
  nlinarith [dist_nonneg (x := u n) (y := B)]

end w357961.w803861

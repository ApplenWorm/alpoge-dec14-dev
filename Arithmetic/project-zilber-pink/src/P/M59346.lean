module
public import P.M30227
public import P.M45441
public import P.M73340

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w093547 {L : Type} [w694147 L] {y : w560912 L} {δ R S : ℝ} (h : w510657 y δ R) (hRS : R ≤ S) :
    w510657 y δ S := by
  unfold w510657 at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem w925144 {L : Type} [w694147 L] {δ : ℝ} (hδ : 0 < δ) : w510657 (0 : w560912 L) δ 0 := by
  unfold w510657
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · have key : a ≤ 0 ↔ δ * ⌈a / δ⌉ ≤ 0 := by
      constructor
      · intro ha
        have : ⌈a / δ⌉ ≤ 0 := Int.ceil_le.2 (by simpa using div_nonpos_of_nonpos_of_nonneg ha hδ.le)
        exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
      · intro h
        have h' : (⌈a / δ⌉ : ℝ) ≤ 0 := by
          by_contra hc
          push_neg at hc
          linarith [mul_pos hδ hc]
        have : a / δ ≤ 0 := le_trans (Int.le_ceil _) h'
        by_contra ha
        push_neg at ha
        linarith [div_pos ha hδ]
    rw [w560912.w767154, w560912.w767154]
    by_cases ha : a ≤ 0
    · rw [if_pos ha, if_pos (key.1 ha)]
    · rw [if_neg ha, if_neg (fun h => ha (key.2 h))]
  · rw [w560912.w767154, if_pos (by norm_num)]
  · rw [w560912.w767154, if_neg (not_le.2 ha)]

variable (w : w178017)

theorem w178017.w533790 {x : w.A.M.F} {R B e δ : ℝ} (hx : w.v090508 x R B e) (hδ : 0 < δ) :
    ∃ y : w.A.M.F, w.A.w152852 y ∧ w510657 y δ (R + 2 * δ) ∧ w.d.D y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.v463997| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, w850081⟩ := hy₀.v189190 w.w727006 hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, w850081⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold w510657
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem w178017.w567268 {y z : w.A.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (w971534 : w.A.w152852 y)
    (w001209 : w.A.w152852 z) (hy : w510657 y δ S) (hz : w510657 z δ S) :
    w.d.D (y ⊞₂ z) ≤ w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, w.A.v345744 P y z * Real.log P ≤
        w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ)) ∧
      ∀ P, dist (w.A.w420401 P (y ⊞₂ z)) (w.A.w420401 P y ⊞₂ w.A.w420401 P z) ^ 2 ≤ 8 * S * w.A.v345744 P y z := by
  refine ⟨?_, ?_, fun P => (v622112.w462413 w.d hδ w971534 w001209 hy hz P).1⟩
  · have h := v622112.w659418 w.d (v746865.v001272.triv w.A) w.w727006.box hδ hS w971534 w001209 hy hz
    simpa only [v622112.w115126] using h
  · intro s
    have w046396 := w.w727006.box y z δ S hδ hS w971534 w001209 hy hz
    have hsum := v622112.w729384 w.d hδ w971534 w001209 hy hz
    have hD := v622112.w285291 w.d (w971534.box w001209)
    have w463900 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
      Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h1 : ∑ P ∈ s, Real.log P * w.A.v345744 P y z ≤ ∑' P : Nat.Primes, Real.log P * w.A.v345744 P y z :=
      hsum.sum_le_tsum s (fun P _ => mul_nonneg (w463900 P) (v746865.w643934 P y z))
    have h2 : ∑ P ∈ s, w.A.v345744 P y z * Real.log P = ∑ P ∈ s, Real.log P * w.A.v345744 P y z :=
      Finset.sum_congr rfl fun P _ => mul_comm _ _
    unfold v622112.w354763 at w046396
    linarith

end w883580

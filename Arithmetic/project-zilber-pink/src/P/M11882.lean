module

public import P.M34102
public import P.M88122
public import P.M07387
public import P.M19127

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w352097
open w903466

section Lattice
variable {L : Type*} [w694147 L]

private theorem w033670 (x : w560912 L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.v311397 a ≤ (x.v311397 b).v933416 δ := by
  intro c
  simp only [w560912.w328518, w560912.w664324]
  split_ifs <;> first
    | exact le_top | exact bot_le | (exfalso; linarith) | exact x.anti (by linarith)

theorem w052537 (hm : v296260 L = 1) (x : w560912 L) (a b : ℝ≥0) :
    dist (x.v311397 a) (x.v311397 b) ≤ |(a : ℝ) - b| := by
  have e : (b : ℝ) - a ≤ |(a : ℝ) - b| := by rw [abs_sub_comm]; exact le_abs_self _
  have h := w560912.w363269 (abs_nonneg _) (w033670 x (le_abs_self _) e)
    (w033670 x e (le_abs_self _))
  rwa [hm, Real.sqrt_one, mul_one] at h

theorem w291664 (a : ℝ≥0) : (0 : w560912 L).v311397 a = 0 :=
  (w560912.w072133.mono a.coe_nonneg).w630759

theorem w979750 (hm : v296260 L = 1) (x : w560912 L) : dist x x.w219048 = |x.v463997| := by
  rw [dist_comm, w560912.w219048, w560912.w287306 hm, abs_neg]

theorem w002544 (hm : v296260 L = 1) {x : w560912 L} {r : ℝ} (h : x.v804745 r) (hr : 0 ≤ r) :
    |x.v463997| ≤ r := by
  have h₁ := w560912.w869930 hm x 0
  rw [w560912.w745794, sub_zero] at h₁
  exact h₁.trans (h.w847700 hr hm.le)

private theorem w768007 (x : w560912 L) (θ a : ℝ) :
    ((x.v189190 1 θ one_pos).v933416 (-θ)).step a = x.step (θ + ⌈a⌉) := by
  simp only [w560912.w328518, w560912.w722726, sub_neg_eq_add, add_sub_cancel_right, div_one,
    one_mul]

end Lattice

section w199009
variable {K : Type} [Field K] {M : w322504.{0} K} {y : M.F} {ρ : ℕ}

theorem w755830 (h : w904492.w327685 y ρ) (n : ℕ) : w904492.w327685 (y.v311397 n) n := by
  refine w904492.w327685.w990939 (fun a => ?_) (by simpa using w560912.w750666 y n)
  have key : ∀ k : ℤ, a ≤ k ↔ (⌈a⌉ : ℝ) ≤ k := fun k => by rw [Int.cast_le, Int.ceil_le]
  have k₁ := key (-n)
  have k₂ := key n
  push_cast at k₁ k₂
  simp only [w560912.w664324, NNReal.coe_natCast, k₁, k₂, h.1 a]

theorem w630759 (h : w904492.w327685 y ρ) : y.v311397 ρ = y :=
  w560912.v804745.w630759 (by rw [NNReal.coe_natCast]; exact h.w694196)

theorem w948806 {r : ℝ} (h : y.v804745 r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    w904492.w327685 ((y.v189190 1 θ one_pos).v933416 (-θ)) (⌈r⌉₊ + 1) := by
  have cN : ∀ n : ℕ, ⌈-(n : ℝ)⌉ = -(n : ℤ) ∧ ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := fun n =>
    ⟨by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith,
      by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith⟩
  have hr := Nat.le_ceil r
  obtain ⟨h₀, h₁⟩ := hθ
  refine ⟨fun a => by rw [w768007, w768007, Int.ceil_intCast], ?_, ?_⟩
  · rw [w768007, (cN _).1]
    exact h.low _ (by push_cast; linarith)
  · rw [w768007, (cN _).2]
    exact h.high _ (by push_cast; linarith)

theorem w028290 {A : w058570 K} {y : A.M.F} (h : w904492.w327685 y ρ) (g : w354531 v642603) :
    w904492.w327685 (A.v481252 g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [w058570.w372066, w058570.w372066, h.1 a]
  · rw [w058570.w372066, h.2.1]; simp
  · rw [w058570.w372066, h.2.2]; simp
end w199009

section w075803
variable {A : v746865} (d : v622112 A) {y z : A.M.F}

theorem w136977 (A : v746865) : v296260 (A.M.Sub Unit) = 1 := A.mass

theorem w577488 (y : A.M.F) (c : ℝ) : d.D (y.v933416 c) = d.D y := by
  unfold v622112.D
  exact congrArg Neg.neg (integral_sub_right_eq_self (fun b => d.deg (y.step b)) c)

theorem w317189 (w971534 : A.w152852 y) (t : ℝ≥0) : ∃ y', A.w152852 y' ∧ d.D y' ≤ t * d.D y ∧
    dist y' (t • y) ≤ 2 ∧ ∀ ρ, w904492.w327685 y ρ → w904492.w327685 y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.w277124 (w971534.smul t) one_pos
  refine ⟨_, ((w971534.smul t).v189190 θ one_pos).v933416 (-θ), ?_, ?_,
    fun ρ h => w948806 (h.w694196.smul t) hθ⟩
  · rw [w577488, ← d.w179796 t 0 y, w560912.w352774]; exact hD
  refine (w560912.w363269 (by norm_num : (0 : ℝ) ≤ 2) (fun a => ?_) fun a => ?_).trans
    (by simp [w136977 A])
  · rw [w768007, w560912.w328518]; exact w560912.anti _ (by linarith [Int.le_ceil a, hθ.1])
  · rw [w560912.w328518, w768007]
    exact w560912.anti _ (by linarith [Int.ceil_lt_add_one (a - 2), hθ.2])

theorem w866923 {ρ : ℕ} (w971534 : A.w152852 y) (hy : w904492.w327685 y ρ) (a : ℝ≥0) :
    ∃ y', A.w152852 y' ∧ d.D y' ≤ d.D y ∧ dist y' (y.v311397 a).w219048 ≤ 2 ∧
      w904492.w327685 y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := w136977 A
  set n := ⌊(a : ℝ)⌋₊
  have hn₁ : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hN : 2 * (a : ℝ) ≤ ⌈2 * (a : ℝ)⌉₊ := Nat.le_ceil _
  have hc := w755830 hy n
  obtain ⟨m₁, m₂⟩ := abs_le.1 (w002544 hm hc.w694196 n.cast_nonneg)
  set k := ⌊(y.v311397 n).v463997⌋
  have hk₁ := Int.floor_le (y.v311397 n).v463997
  have hk₂ := Int.lt_floor_add_one (y.v311397 n).v463997
  have hk₃ : -(n : ℤ) ≤ k := Int.le_floor.2 (by push_cast; linarith)
  have hk₄ : -(n : ℝ) ≤ k := by exact_mod_cast hk₃
  refine ⟨(y.v311397 n).v933416 (-k), (w971534.v311397 n).v933416 _, ?_, ?_, ?_⟩
  · rw [w577488]; exact d.w969329 w971534 n
  · have h₁ : dist ((y.v311397 n).v933416 (-k)) (y.v311397 n).w219048 ≤ 1 := by
      rw [← w560912.w859308 hm _ (-k), w979750 hm, w560912.w669734, hm, abs_le]
      constructor <;> linarith
    have h₂ := (w560912.w473092 hm _ _).trans (w052537 hm y n a)
    rw [NNReal.coe_natCast, abs_sub_comm, abs_of_nonneg (by linarith)] at h₂
    linarith [dist_triangle ((y.v311397 n).v933416 (-k)) (y.v311397 n).w219048 (y.v311397 a).w219048,
      Nat.lt_floor_add_one (a : ℝ)]
  refine w904492.w327685.w990939 (fun b => ?_) ⟨fun b hb => ?_, fun b hb => ?_⟩ <;>
    simp only [w560912.w328518, sub_neg_eq_add]
  · rw [hc.1, hc.1 (_ + _), Int.ceil_add_intCast, ← Int.cast_add, Int.ceil_intCast]
  · exact hc.w694196.low _ (by linarith)
  · exact hc.w694196.high _ (by linarith)

theorem w977116 {C : ℝ} (hC : 0 ≤ C) (box : d.w292158 C) {r : ℕ} (hr : 1 ≤ r) (w971534 : A.w152852 y)
    (w001209 : A.w152852 z) (hy : w904492.w327685 y r) (hz : w904492.w327685 z r) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hb := box y z 1 r one_pos (by exact_mod_cast hr) w971534 w001209 (w438137.2 hy)
    (w438137.2 hz)
  have hs : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.v345744 ℓ y z := tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) (v746865.w643934 ℓ y z)
  have hl := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < 2 * r) : (0 : ℝ) < 2 * r)
  unfold v622112.w354763 at hb
  rw [div_one] at hb
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hC r.cast_nonneg),
    mul_nonneg hC r.cast_nonneg]
end w075803

end w357961.w075803.w352097

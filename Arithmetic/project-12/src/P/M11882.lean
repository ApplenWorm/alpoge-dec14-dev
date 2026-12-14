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
    x.v311397 a ≤ (x.v311397 b).v933416 δ := fun c => by
  rw [w560912.w328518, w560912.w664324, w560912.w664324]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le

theorem w052537 (hm : v296260 L = 1) (x : w560912 L) (a b : ℝ≥0) : dist (x.v311397 a) (x.v311397 b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using w560912.w363269 (abs_nonneg _) (w033670 x h₁ h₂) (w033670 x h₂ h₁)

theorem w291664 (a : ℝ≥0) : (0 : w560912 L).v311397 a = 0 := (w560912.w072133.mono a.coe_nonneg).w630759

theorem w979750 (hm : v296260 L = 1) (x : w560912 L) : dist x x.w219048 = |x.v463997| := by
  rw [dist_comm, w560912.w219048, w560912.w287306 hm, abs_neg]

theorem w002544 (hm : v296260 L = 1) {x : w560912 L} {r : ℝ} (h : x.v804745 r) (hr : 0 ≤ r) :
    |x.v463997| ≤ r := by
  have := w560912.w869930 hm x 0
  rw [w560912.w745794, sub_zero] at this
  exact this.trans (h.w847700 hr hm.le)
end Lattice

section w199009
variable {K : Type} [Field K] {M : w322504.{0} K} {y : M.F} {ρ : ℕ}

theorem w755830 (h : w904492.w327685 y ρ) (n : ℕ) : w904492.w327685 (y.v311397 n) n := by
  refine .w990939 (fun a => ?_) (w560912.w750666 y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [w560912.w664324, NNReal.coe_natCast, low, high, ← h.1 a]

theorem w630759 (h : w904492.w327685 y ρ) : y.v311397 ρ = y := w560912.v804745.w630759 h.w694196

theorem w948806 {r : ℝ} (h : y.v804745 r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    w904492.w327685 ((y.v189190 1 θ one_pos).v933416 (-θ)) (⌈r⌉₊ + 1) := by
  have step : ∀ a, ((y.v189190 1 θ one_pos).v933416 (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
  have hr := Nat.le_ceil r
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩
  · rw [step, Int.ceil_neg, Int.floor_natCast]
    refine h.low _ ?_
    push_cast
    linarith [hθ.2]
  · rw [step, Int.ceil_add_one, Int.ceil_natCast]
    refine h.high _ ?_
    push_cast
    linarith [hθ.1]

theorem w028290 {A : w058570 K} {y : A.M.F} (h : w904492.w327685 y ρ) (g : w354531 v642603) : w904492.w327685 (A.v481252 g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (v747052.Hom.w922136 _),
    (congrArg _ h.2.2).trans (v747052.Hom.w696044 _)⟩
end w199009

section w075803
variable {A : v746865} (d : v622112 A) {y z : A.M.F}

theorem w136977 (A : v746865) : v296260 (A.M.Sub Unit) = 1 := A.mass

theorem w577488 (y : A.M.F) (c : ℝ) : d.D (y.v933416 c) = d.D y := by
  simpa using d.w179796 1 c y

theorem w317189 (w971534 : A.w152852 y) (t : ℝ≥0) : ∃ y', A.w152852 y' ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, w904492.w327685 y ρ → w904492.w327685 y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.w277124 (w971534.smul t) one_pos
  refine ⟨((t • y).v189190 1 θ one_pos).v933416 (-θ), ((w971534.smul t).v189190 θ one_pos).v933416 _, ?_, ?_,
    fun ρ h => w948806 (h.w694196.smul t) hθ⟩
  · rw [w577488, ← d.w179796 t 0 y, w560912.w352774]
    exact hD
  · have shift := w560912.w287306 (w136977 A) ((t • y).v189190 1 θ one_pos) (-θ)
    have round := w560912.w756577 (θ := θ) one_pos (t • y)
    rw [w136977, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).v189190 1 θ one_pos).v933416 (-θ)) ((t • y).v189190 1 θ one_pos) (t • y), hθ.2]

theorem w866923 {ρ : ℕ} (w971534 : A.w152852 y) (hy : w904492.w327685 y ρ) (a : ℝ≥0) : ∃ y', A.w152852 y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.v311397 a).w219048 ≤ 2 ∧ w904492.w327685 y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := w136977 A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.v311397 n).v463997
  have mean : |m| ≤ n := w002544 hm (w560912.w750666 y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.v311397 n).v933416 (⌈-m⌉ : ℤ), (w971534.v311397 n).v933416 _, ?_, ?_,
    ((w755830 hy n).v933416 _).v558824 ?_⟩
  · rw [w577488]
    exact d.w969329 w971534 n
  · have shift : dist ((y.v311397 n).v933416 (⌈-m⌉ : ℤ)) (y.v311397 n).w219048 ≤ 1 := by
      have e : (y.v311397 n).v933416 (⌈-m⌉ : ℤ) = (y.v311397 n).w219048.v933416 (⌈-m⌉ + m) := by
        rw [w560912.w219048, w560912.w028171]; congr 1; ring
      rw [e, w560912.w287306 hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.v311397 n).w219048 (y.v311397 a).w219048 ≤ 1 := by
      refine (w560912.w473092 hm _ _).trans ((w052537 hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.v311397 n).v933416 (⌈-m⌉ : ℤ)) (y.v311397 n).w219048 (y.v311397 a).w219048]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega

theorem w977116 {C : ℝ} (hC : 0 ≤ C) (box : d.w292158 C) {r : ℕ} (hr : 1 ≤ r) (w971534 : A.w152852 y) (w001209 : A.w152852 z)
    (hy : w904492.w327685 y r) (hz : w904492.w327685 z r) : d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have main := d.w659418 (v746865.v001272.triv A) box one_pos hr' w971534 w001209 (w438137.2 hy) (w438137.2 hz)
  simp only [d.w115126, div_one] at main
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith : (0 : ℝ) ≤ r))
  linarith
end w075803

end w357961.w075803.w352097

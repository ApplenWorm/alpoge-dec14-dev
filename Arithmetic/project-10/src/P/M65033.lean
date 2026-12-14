module

public import P.M84128
public import P.M22195
import P.M11882

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803.w875043
open w903466 w560912

section Shift
variable {L : Type*} [w694147 L] (a : ℝ) (k : ℝ≥0) (y : w560912 L)

def shift : ℤ := ⌊(mid a k y).v463997⌋

def w783368 : w560912 L := (mid a k y).v933416 (-shift a k y : ℤ)

def w766314 : w560912 L := (w433116 a k y).v933416 (shift a k y)

theorem w061887 : w766314 a k y ⊞₂ w783368 a k y = y := by
  rw [w766314, w783368, w861523, w661912, w861523, w661912, w893494, w028171]
  simp

theorem w799703 : w496816 (w766314 a k y) (w783368 a k y) :=
  (w269342.v933416 _).w957266 (w491463.v933416 _)

variable (hm : w357961.v296260 L = 1)
include hm

theorem w786437 : |(w783368 a k y).v463997| ≤ 1 := by
  rw [w783368, w669734, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).v463997, Int.lt_floor_add_one (mid a k y).v463997]

theorem w762616 : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (w352097.w002544 hm (w213376 (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).v463997, Int.lt_floor_add_one (mid a k y).v463997]

theorem w252313 : (w783368 a k y).v804745 (2 * k + 1) :=
  (w168240 w213376 (by simpa only [Int.cast_neg, abs_neg] using w762616 a k y hm)).mono
    (by linarith)

theorem w275943 {v : w560912 L} {r : ℝ} (h : v.v804745 r) :
    ∃ w : w560912 L, w.v804745 (r + (2 * k + 1)) ∧ dist (w766314 a k y) w ≤ dist y v :=
  ⟨(w433116 a k v).v933416 (shift a k y), (w168240 (w157092 h) (w762616 a k y hm)).mono (by linarith),
    (w600814 _ _ _).trans_le (w605761 y v)⟩

theorem w627817 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (w783368 a k y).w219048 (t • v777704 (y.step j)).w219048 ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have w599225 : dist (mid a k y) (k • v777704 (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (w189135 (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : w903466.w225675 (v777704 (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (w603083 _)).1 ((w626534 _).trans_le ((w021539 _).trans_eq hm))
  have w617739 : dist (k • v777704 (y.step j)) (t • v777704 (y.step j)) ≤ |(k : ℝ) - t| :=
    (w373261 k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [w783368, w859308 hm]
  exact (w473092 hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add w599225 w617739))
end Shift

section w199009
variable {K : Type} [Field K] {M : w322504.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem w192046 (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem w749049 (h : w904492.w327685 y ρ) : w904492.w327685 (mid a k y) k := by
  refine .w990939 (fun c => ?_) w213376
  have low := w192046 c 0
  have high := w192046 c k
  push_cast at low high
  simp only [w767434, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem w985608 (h : w904492.w327685 y ρ) : w904492.w327685 (w433116 a k y) (ρ + k) := by
  refine .w990939 (fun c => ?_) ((w157092 h.w694196).mono (by simp))
  simp only [w155623, NNReal.coe_natCast, w192046, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

private theorem w456878 (hm : w357961.v296260 (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := w762616 a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem w779579 (hm : w357961.v296260 (M.Sub Unit) = 1) (h : w904492.w327685 y ρ) : w904492.w327685 (w783368 a k y) (2 * k + 1) :=
  ((w749049 a k h).v933416 _).v558824 (by have := w456878 a k hm y; omega)

theorem w746606 (hm : w357961.v296260 (M.Sub Unit) = 1) (h : w904492.w327685 y ρ) :
    w904492.w327685 (w766314 a k y) (ρ + (2 * k + 1)) :=
  ((w985608 a k h).v933416 _).v558824 (by have := w456878 a k hm y; omega)
end w199009

section w075803
variable {R : w913560} {S : v232698 R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem w669865 (h : S.A.w152852 y) : S.A.w152852 (w783368 a k y) := h.w432564 (w491463.v933416 _)

theorem w962658 (h : S.A.w152852 y) : S.A.w152852 (w766314 a k y) := h.w432564 (w269342.v933416 _)

theorem w631218 (h : w904492.w327685 y ρ) : S.d.D (w766314 a k y) + S.d.D (w783368 a k y) = S.d.D y := by
  have w013022 := w746606 a k (w352097.w136977 S.A) h
  have w066629 := w779579 a k (w352097.w136977 S.A) h
  obtain ⟨w501155, sum⟩ := v232698.w516112 w013022 w066629 (w799703 _ _ y) S.d.deg
  rw [← w501155.w266065 _ S.d.w978364 S.d.w379882, ← w013022.w266065 _ S.d.w978364 S.d.w379882,
    ← w066629.w266065 _ S.d.w978364 S.d.w379882, w061887] at sum
  simp only [v622112.D, sum, neg_add]

theorem w904800 (fin : S.A.w152852 y) (h : w904492.w327685 y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (w783368 a k y) := by
  obtain ⟨j, hj, w814347⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • v777704 (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.w086212, ← NNReal.coe_natCast, ← S.d.w179796 _ 0, w352774]
  rw [← flat, w783368, w352097.w577488]
  refine neg_le_neg (integral_mono (S.d.w788067 (fin.w432564 w491463))
    (S.d.w788067 ((v746865.w152852.v777704 (fin.2 _)).smul _)) fun c => ?_)
  simp only [w767434, w717143, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine w814347 _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end w075803

end w357961.w075803.w875043

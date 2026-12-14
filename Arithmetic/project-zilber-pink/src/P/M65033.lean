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
  rw [w766314, w783368, w861523, w661912 (w433116 a k y), w861523, w028171,
    w661912, w893494]
  simp

theorem w799703 : w496816 (w766314 a k y) (w783368 a k y) :=
  (w269342.v933416 _).w957266 (w491463.v933416 _)

variable (hm : w357961.v296260 L = 1)
include hm

theorem w786437 : |(w783368 a k y).v463997| ≤ 1 := by
  have h₀ := Int.floor_le (mid a k y).v463997
  have h₁ := Int.lt_floor_add_one (mid a k y).v463997
  rw [w783368, w669734, hm, abs_le, shift]
  push_cast
  constructor <;> linarith

theorem w762616 : |(shift a k y : ℝ)| ≤ k + 1 := by
  have hw := abs_le.1 (w352097.w002544 hm
    (w213376 (a := a) (k := k) (y := y)) k.coe_nonneg)
  have h₀ := Int.floor_le (mid a k y).v463997
  have h₁ := Int.lt_floor_add_one (mid a k y).v463997
  rw [abs_le, shift]
  constructor <;> linarith [hw.1, hw.2]

theorem w252313 : (w783368 a k y).v804745 (2 * k + 1) := by
  have := w168240 (w213376 (a := a) (k := k) (y := y)) (s := k + 1)
    (c := ((-shift a k y : ℤ) : ℝ)) (by simpa using w762616 a k y hm)
  exact two_mul (k : ℝ) ▸ add_assoc (k : ℝ) k 1 ▸ this

theorem w275943 {v : w560912 L} {r : ℝ} (h : v.v804745 r) :
    ∃ w : w560912 L, w.v804745 (r + (2 * k + 1)) ∧ dist (w766314 a k y) w ≤ dist y v := by
  refine ⟨(w433116 a k v).v933416 (shift a k y), ?_, ?_⟩
  · have := w168240 (w157092 (a := a) (k := k) h) (w762616 a k y hm)
    convert this using 1
    ring
  · rw [w766314, w600814]
    exact w605761 y v

theorem w627817 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (w783368 a k y).w219048 (t • v777704 (y.step j)).w219048 ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have unit : w903466.w225675 (v777704 (y.step j)).w219048 ≤ 1 := (w257955 hm _).trans <| by
    nlinarith [w626534 (y.step j), (w919496.w543731 (le_top (a := y.step j))).trans_eq hm,
      (dist_nonneg : 0 ≤ w903466.w225675 (v777704 (y.step j)))]
  have w305471 := Real.abs_le_sqrt (w189135 (y := y) h₀ h₁)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg, abs_of_nonneg dist_nonneg] at w305471
  rw [w783368, w859308 hm]
  refine (dist_triangle _ ((k : ℝ≥0) • v777704 (y.step j)).w219048 _).trans
    (add_le_add ((w473092 hm _ _).trans w305471) ?_)
  rw [w500733, w500733, w903466.w373261]
  exact mul_le_of_le_one_right (abs_nonneg _) unit

end Shift

section w199009
variable {K : Type} [Field K] {M : w322504.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem w749049 (h : w904492.w327685 y ρ) : w904492.w327685 (mid a k y) k := by
  refine w904492.w327685.w990939 (fun c => ?_) (by simpa using w213376 (a := a) (k := k) (y := y))
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ k ↔ c ≤ k := by exact_mod_cast Int.ceil_le
  simp only [w767434, NNReal.coe_natCast, e, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem w985608 (h : w904492.w327685 y ρ) : w904492.w327685 (w433116 a k y) (ρ + k) := by
  refine w904492.w327685.w990939 (fun c => ?_) (by simpa using w157092 (a := a) (k := k) h.w694196)
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ a ↔ c ≤ a := by exact_mod_cast Int.ceil_le (z := a)
  simp only [w155623, NNReal.coe_natCast, e]
  split_ifs
  · exact h.1 c
  · rw [h.1, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

theorem w779579 (hm : w357961.v296260 (M.Sub Unit) = 1) (h : w904492.w327685 y ρ) :
    w904492.w327685 (w783368 a k y) (2 * k + 1) :=
  .w990939 ((w749049 a k h).v933416 _).1 (by simpa using w252313 (a : ℝ) (k : ℝ≥0) y hm)

theorem w746606 (hm : w357961.v296260 (M.Sub Unit) = 1) (h : w904492.w327685 y ρ) :
    w904492.w327685 (w766314 a k y) (ρ + (2 * k + 1)) := by
  refine .w990939 ((w985608 a k h).v933416 _).1 ?_
  rw [w766314]
  convert w168240 (w157092 (a := a) (k := k) h.w694196)
    (w762616 (a : ℝ) (k : ℝ≥0) y hm) using 1
  push_cast
  ring

end w199009

section w075803
variable {R : w913560} {S : v232698 R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem w669865 (h : S.A.w152852 y) : S.A.w152852 (w783368 a k y) :=
  (h.w432564 w491463).v933416 _

theorem w962658 (h : S.A.w152852 y) : S.A.w152852 (w766314 a k y) :=
  (h.w432564 w269342).v933416 _

theorem w631218 (h : w904492.w327685 y ρ) :
    S.d.D (w766314 a k y) + S.d.D (w783368 a k y) = S.d.D y := by
  have hr := w985608 a k h
  have hw := w749049 a k h
  obtain ⟨hb, hs⟩ := v232698.w516112 hr hw (w269342.w957266 w491463) S.d.deg
  rw [w766314, w783368, w352097.w577488, w352097.w577488]
  unfold v622112.D
  conv_rhs => rw [← w893494 (a : ℝ) (k : ℝ≥0) y]
  rw [hr.w266065 _ S.d.w978364 S.d.w379882, hw.w266065 _ S.d.w978364 S.d.w379882,
    hb.w266065 _ S.d.w978364 S.d.w379882, hs]
  ring

theorem w904800 (fin : S.A.w152852 y) (h : w904492.w327685 y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (w783368 a k y) := by
  let g (i : ℤ) := -S.d.deg ((mid (a : ℝ) (k : ℝ≥0) y).step i)
  obtain ⟨i, hi, w814347⟩ := Finset.exists_min_image (Finset.Ioc 0 (k : ℤ)) g ⟨1, by simp; omega⟩
  simp only [Finset.mem_Ioc] at hi
  refine ⟨a + i, by omega, by omega, ?_⟩
  rw [w783368, w352097.w577488, v622112.D, (w749049 a k h).w266065 _ S.d.w978364
    S.d.w379882, ← Finset.sum_neg_distrib]
  have top : (i : ℝ) ≤ k := by exact_mod_cast hi.2
  calc _ = ∑ _x ∈ Finset.Ioc 0 (k : ℤ), g i := by simp [g, w767434, hi.1.not_ge, top]
    _ ≤ _ := Finset.sum_le_sum w814347
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (by omega))
      fun x hx hx' => by simp at hx hx'; simp [g, w767434, show x ≤ 0 by omega, S.d.w379882]

end w075803

end w357961.w075803.w875043

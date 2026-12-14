module
public import P.M19127
import P.M75190
import P.M80034

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

structure v174840 (M : w322504.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  w224517 : w560912.w880964 z z'
  int : w327685 z R
namespace v174840
variable (c : v174840 M)
private theorem w402666 : w455130.v916798 c.z c.z' c.R (w455130.w394997 c.w224517 c.int).choose :=
  (w455130.w394997 c.w224517 c.int).choose_spec
theorem w318804 : w327685 c.z' c.R := w455130.w352986 c.w224517 c.int
theorem w586972 (n : ℕ) : w560912.w880964 ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.w224517.smul n
def smul (n : ℕ) : v174840 M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.w586972 n, c.int.smul n⟩
def w888118 (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ w264436 fun _ => c.z.step m) ⊔ w264436 fun _ => c.z.step (m + 1)) ⊓ w264436 fun _ => c.z'.step (-m)
theorem w419972 (ι : Type) [Fintype ι] : Monotone (c.w888118 ι) := fun _ _ h => w455130.w826480 h
theorem w947992 (ι : Type) [Fintype ι] (S : M.Sub ι) : w322504.w553964 (c.w888118 ι S) = w322504.w553964 S := c.w402666.w554937 S
theorem w601996 (ι : Type) [Fintype ι] : c.w888118 ι ⊤ = ⊤ := c.w402666.w572680
theorem w044499 (ι : Type) [Fintype ι] : c.w888118 ι ⊥ = ⊥ := c.w402666.w119263
theorem w601505 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.w888118 ι A).map t ≤ c.w888118 κ (A.map t) := c.w402666.w804220 t A
theorem w640658 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.w888118 ι (B.v663963 t) ≤ (c.w888118 κ B).v663963 t := c.w402666.w573948 t B
theorem w057708 {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.w888118 (ι ⊕ κ) (A.w530411 B) = (c.w888118 ι A).w530411 (c.w888118 κ B) := c.w402666.w718561 A B
def w954380 : w322504.w976979 M M where
  w779923 ι _ := ⟨c.w888118 ι, c.w419972 ι⟩
  w554937 ι _ := c.w947992 ι
  w572680 ι _ := c.w601996 ι
  map_le := c.w601505
  le_comap := c.w640658
  w718561 := c.w057708
theorem w560988 (S : M.Sub Unit) : w560912.w911999 c.z c.z' (c.w888118 Unit S) := c.w402666.w457308 S
theorem w926285 {S : M.Sub Unit} (h : w560912.w911999 c.z c.z' S) : c.w888118 Unit S = S := c.w402666.w772401 h
theorem w693109 (x : M.F) : w530770 (c.w954380.w392085 x) c.z = w530770 x c.z := by
  have key : ∀ S : M.Sub Unit, w530770 (w560912.v777704 (w455130.w779923 c.z c.z' S)) c.z = w530770 (w560912.v777704 S) c.z :=
      fun S => by
    have h₁ := c.int.w649972 (w455130.w779923 c.z c.z' S)
    rw [c.w402666.w554937, Finset.sum_congr rfl fun i _ => c.w402666.w592379 S _] at h₁
    linarith [c.int.w649972 S]
  rw [w560912.w447700, w560912.w447700]
  simp only [show ∀ a, (c.w954380.w392085 x).step a = w455130.w779923 c.z c.z' (x.step a) from fun _ => rfl,
    key]
end v174840

theorem v174840.v420153 (c : v174840 M) : ∃ π : ℤ → M.tov747052.w775052, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, v747052.Sub.v945542 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, v747052.Sub.v945542 (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, v747052.Sub.v945542 (π i) ⊤) ∧
    ∀ S : M.Sub Unit, w560912.w911999 c.z c.z' S ↔ ∀ m, S.v945542 (π m) ≤ S :=
  ⟨w455130.v382616 _, c.w402666.w479097, fun _ _ h => c.w402666.w982100 h, c.w402666.w456722,
    c.w402666.w552211, c.w402666.w750297, c.w402666.w389788, c.w402666.w023243⟩
theorem w991885 {n n' : M.F} (h : w560912.w880964 n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : v174840 M, c.R = R ∧ c.z = w381057 R ((δ⁻¹ • n).v933416 θ) ∧
      (∀ S, w560912.w911999 n n' S → w560912.w911999 c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have w472162 : (0 : ℝ) < δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
  have hφ := w455130.w226481 (θ := θ) (R := R) w472162
  have hφ' := w455130.w377625 (θ := θ) (R := R) w472162
  rw [← w455130.w621522 w472162 n]
  have int : w327685 (w560912.comp _ hφ n) R := w455130.w621522 w472162 n ▸ w179018 R _
  exact ⟨⟨_, _, R, h.comp _ hφ hφ', int⟩, rfl, rfl, fun S hS => h.w718488 _ hφ hφ' hS,
    fun m lo hi => w455130.w599994 w472162 n' lo hi⟩
theorem w957648 {n n' : M.F} (h : w560912.w880964 n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : v174840 M, c.R = R ∧ c.z = w381057 R ((δ⁻¹ • n).v933416 θ) ∧
      ∀ S, w560912.w911999 n n' S → w560912.w911999 c.z c.z' S :=
  (w991885 h hδ θ R).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
end w904492
namespace w080701
export w904492 (v174840)
end w080701
end w357961

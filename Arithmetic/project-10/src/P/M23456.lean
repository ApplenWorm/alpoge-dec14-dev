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
theorem w318804 : w327685 c.z' c.R := w455130.w352986 c.w224517 c.int
theorem w586972 (n : ℕ) : w560912.w880964 ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.w224517.smul n
def smul (n : ℕ) : v174840 M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.w586972 n, c.int.smul n⟩
def w888118 (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ w264436 fun _ => c.z.step m) ⊔ w264436 fun _ => c.z.step (m + 1)) ⊓ w264436 fun _ => c.z'.step (-m)
private theorem w402666 : w455130.v916798 c.z c.z' c.R (w455130.w394997 c.w224517 c.int).choose :=
  (w455130.w394997 c.w224517 c.int).choose_spec
theorem w419972 (ι : Type) [Fintype ι] : Monotone (c.w888118 ι) := w455130.w826480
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
  have law : w560912.w663959 (c.w954380.w392085 x) c.z = w560912.w663959 x c.z := w560912.w562734 _ _ fun a b =>
    (w560912.w076839 x c.z a b).trans (c.w402666.w592379 (x.step a) b).symm
  rw [w560912.w360990, w560912.w360990, law]
end v174840

theorem v174840.v420153 (c : v174840 M) : ∃ π : ℤ → M.tov747052.w775052, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, v747052.Sub.v945542 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, v747052.Sub.v945542 (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, v747052.Sub.v945542 (π i) ⊤) ∧
    ∀ S : M.Sub Unit, w560912.w911999 c.z c.z' S ↔ ∀ m, S.v945542 (π m) ≤ S :=
  have h := c.w402666
  ⟨w455130.v382616 _, h.w479097, fun _ _ => h.w982100, h.w456722, h.w552211, h.w750297, h.w389788,
    h.w023243⟩
theorem w991885 {n n' : M.F} (h : w560912.w880964 n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : v174840 M, c.R = R ∧ c.z = w381057 R ((δ⁻¹ • n).v933416 θ) ∧
      (∀ S, w560912.w911999 n n' S → w560912.w911999 c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := w455130.w621522 (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (w455130.w226481 pos) (w455130.w377625 pos), eq ▸ w179018 R _⟩, rfl, eq,
    fun _ => h.w718488 _ (w455130.w226481 pos) (w455130.w377625 pos), fun _ => w455130.w599994 pos n'⟩
theorem w957648 {n n' : M.F} (h : w560912.w880964 n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : v174840 M, c.R = R ∧ c.z = w381057 R ((δ⁻¹ • n).v933416 θ) ∧
      ∀ S, w560912.w911999 n n' S → w560912.w911999 c.z c.z' S :=
  (w991885 h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end w904492
namespace w080701
export w904492 (v174840)
end w080701
end w357961

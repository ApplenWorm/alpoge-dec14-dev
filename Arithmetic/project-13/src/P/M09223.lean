import P.M41697
import P.M44363
import P.M26075
import P.M23309
import P.M14770
import P.M04007
import P.M60705
import P.M38138
import P.M17587
import P.M72764
import P.M35199
import P.M28137
import P.M56307
import P.M34170
import P.M89925
import P.M05968
import P.M31552
import P.M79082
import P.M11191
import P.M04901
import P.M44652
import P.M93498
import P.M44118
import P.M14500
import P.M37527
import P.M43051
import P.M85888
import P.M11848
import P.M01568
import P.M91635
import P.M82907
import P.M79669
import P.M33352
import P.M80970
import P.M81211
import P.M81492
import P.M05060
import P.M40448
import P.M42316
import P.M14841
import P.M19687
import P.M78325
import P.M15264
import P.M28769
import P.M33051
import P.M68042
import P.M29501
import P.M00409
import P.M65696
import P.M28530
import P.M98778
import P.M40786
import P.M70776
import P.M18430

namespace w439130.w564828
open E
def w783123 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 *
    (s + 2))
def w935577 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def w100910 (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ w100910 j
def v776834 (j : ℕ) : ℕ := 600 * j
def v791575 (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def w179566 (j : ℕ) : ℕ := 10 * v791575 j * (2 * w100910 j + 5)
def w649828 (j : ℕ) : ℕ := 2 * w179566 j + 77 * v791575 j
def size (j : ℕ) : ℕ := w391297 (v776834 j) (w649828 j)
    (w846084.w858573 2 (depth j) (w649828 j))
def w710886 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  B (3 * v776834 j + 5) 2 (depth j + 1) (size j) + 2
end w439130.w564828

noncomputable section
namespace w439130.w564828
open E w357961

def w877623 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
      Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k →
        C ι κ φ n s k (F a s n k) (F a s n k)

def w192611 : Prop := ∀ F, w877623 w157367 F → w877623 v285448 (w935577 F)

def w771819 : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def w590723 : Prop := ∀ n B x : ℕ, B ≤ w351061.w719260 2 x → w252312 (n + 2) B →
  w351061.w481361 (1 / (n + 1)) (w351061.w719260 3 (x + 1) : ℕ)
def w451474 (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (w351061.w856042 (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def w925023 : Prop := ∀ A C : ℕ, 0 < A →
    (∀ j, 2 ≤ j → ∃ B ≤ w351061.w719260 2 (A * j + C), w252312 j B) →
  w451474 A (A + C + 1 : ℕ)

end w439130.w564828

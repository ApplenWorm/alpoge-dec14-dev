import P.M45729
import P.M35780

set_option autoImplicit false
noncomputable section
namespace w399838.Z
open w581521 w581521.Z w581521.H Matrix
open Module (finrank)
open Height (logHeight₁)
def w299560 : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℂ) (f : ℕ → ℕ) (s : ℕ), w524132 s → (∀ n, w299695.w731930 3 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, w056784.H.w558391 x ∅ ∅ (w299695.w731930 1 (f^[i] s)) (f^[i + 1] s) I p
def w636366 : Prop := ∀ (k : w870640) [NumberField k] (s R : ℕ) (w : Fin s → k) (z : k), w524132 R → s ≤ R → w647678 R w z →
  logHeight₁ z ≤ A 1 R * (∑ a, logHeight₁ (w a) + finrank ℚ k)
def w260925 : Prop := w056784.H.w776904 (w299695.w731930 20) → w636366 → w135584 → w422527 → w430536 → w441755 → w064892 → w819712 → w993617
section
variable (D : w063846) (R b : ℕ)
def w451505 : Prop := ∀ q ≤ R, 0 < q → ∀ α, w802580 D q α → ∃ γ ∈ D.w499190 3, w599178 b (w430843 γ * α)
def w690309 : Prop := ∀ q ≤ R, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → w427199 D.n ℚ), M + a ≤ b ∧ 𝒜 0 = 1 ∧ w816164 M 𝒜 ∧ (∀ i, w599178 b (𝒜 i)) ∧
  ∀ α, w802580 D q α → ∃ i, ∃ δ ∈ D.w499190 3, α = w430843 δ * 𝒜 i
variable {D}
def w674422 (C : D.v410370) (c : ℕ) : Prop := ∀ y (k : w870640) [NumberField k] (r : ℝ), C.w231743 k y → w022940 C k y r →
  C.v489348 k y ((finrank ℚ k + 2) ^ c * (r + 1))
end
variable (F : ℕ → ℕ) (S : w911996)
def w601553 := w276988.w139441 F w451505
def w383877 := w276988.w139441 F w690309
def w248441 : Prop := ∀ D R, w224615 D R → ∃ c, w328335 (S.C D) c F (F R)
def w493620 : Prop := ∀ D R, w224615 D R → w674422 (S.C D) (F R)
def w514035 : Prop := ∀ F, w265480 F → w399838.w883958 F → w276988.w963937 F → w601553 (w733626 F)
def w599279 : Prop := ∀ F, w265480 F → w601553 F → w383877 (w733626 F)
def w029631 : Prop := ∀ F S, w265480 F → w451509 F S → w399838.w883958 F → w276988.w731612 F → w276988.w832119 F → w276988.w795207 F → w276988.w066017 F S → w276988.w355539 F S → w276988.w633148 F S →
  w383877 F → w248441 (w733626 F) S
def w952184 : Prop := w621237 → ∀ F S, w265480 F → w248441 F S → w493620 (w733626 (v023688 (w733626 F))) S
end w399838.Z

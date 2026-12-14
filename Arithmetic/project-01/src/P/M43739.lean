import P.M92031
import P.M00987

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M L : w870640} [NumberField K] [NumberField M] [NumberField L] {A : w589644 K} {e : w340002 →+* ℂ}
  {ε : ℚ → w340002} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w811617 n →ₗ[ℚ] w811617 (Fin g)}

structure w265173 (X : Ab M e ε (Fin g)) (π : w811617 (Fin g) →+ v790910.w207321 A) (W : Matrix n n ℂ)
    (φ : ι → w811617 n →ₗ[ℚ] w811617 (Fin g)) (l : ℕ) : Prop where
  w774495 : w269095 A X π
  sg : w421579 W
  iso : v463352 W X.Ω φ l
  w069986 : ∀ x : ι → w811617 (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ w123946.w829584 n
  up : ∀ a ∈ w123946.w829584 n, ∀ i, π (l • φ i a) = 0

def w925012 (ε : ℚ → w340002) (π : w811617 (Fin g) →+ v790910.w207321 A) (φ : ι → w811617 n →ₗ[ℚ] w811617 (Fin g)) (γ : v419327 K) :
    Prop :=
  w409063 A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (w419095 a b)) = ε (w419095 (U a) (U b))) →
    ∃ U' : w811617 n →ₗ[ℚ] w811617 n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ w123946.w829584 n → U' a - a ∈ w123946.w829584 n

def w733712 {C : Type} [AddCommGroup C] (w : v419327 K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : w340002 →+* PadicAlgCl p) (γ : v419327 K), m < p → w963085 i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end w357067.w664428

end

import P.M98206
import P.M05632
import P.M57335
import P.M50399
import P.M06476
import P.M82723

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure w392597 (E : ℚ → k) (θ : w811617 n → k) : Prop where
  w178655 : w702885 2 E θ
  w833144 : ∀ a : Fin 4 → w811617 n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : w529675 n 2, E (w419095 (w837989 b) (∑ j, a j)) * ∏ i, θ (a i + w837989 b)

def w157196 (a : w811617 n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ w829584 n

def w467740 (θ : w811617 n → k) : Prop := ∀ a, w157196 a → ∃ b, 2 • b ∈ w829584 n ∧ θ (a + b) ≠ 0

def w682678 (E : ℚ → k) (θ θ' : w811617 n → k) (a a' : w811617 n) : Prop :=
  ∃ c : k, c ≠ 0 ∧ w972854 4 E θ a = c • w972854 4 E θ' a'

def w313887 (P : w529675 n r → Prop) : Prop := ∀ b : w529675 n r, ∃ b', 4 • (w837989 b' - w837989 b) ∈ w829584 n ∧ P b'

def w044580 {R : Type} [CommRing R] (e : R →+* ℂ) (y : w529675 n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ w421579 Ω ∧ ∀ b, w385834 Ω (v382633 (w837989 b)) = c * e (y b)

def w161820 {p : ℕ} [Fact p.Prime] (ε : w340002 →+* PadicAlgCl p) (y : w529675 n r → w340002) : Prop :=
  w313887 fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

def w246276 (A : Matrix (n ⊕ n) (n ⊕ n) ℤ) (a : w811617 n) : w811617 n :=
  (fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inl i),
    fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inr i))

section
variable {l : ℕ} (m : Fin l → w529675 (Fin g) r) (f : Fin l → Fin g → ℤ)

def v376252 (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def row (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with v376252 m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def w273579 (ζ : k) (D : ℕ) (N : ℕ∞) (y : w529675 (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → w529675 (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * row m ζ M = 0) → ∑ m, x m * ∏ j, y (m j) = 0

def w899098 (g r : ℕ) : w529675 (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end w357067.K

end

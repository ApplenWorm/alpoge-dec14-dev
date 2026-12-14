import P.M94097
import P.M63081
import P.M60840

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace w357067.w664428

variable {K M : w870640} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g : ℕ}

abbrev w632472 (A : w589644 K) (e : w340002 →+* ℂ) := w300491 A (e.comp (algebraMap K w340002))

abbrev w391106 (A : w589644 K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) : w632472 A e →+ w632472 A e :=
  w300491.map A (σ : ℂ →+* ℂ) (w509223 h)

structure w062698 (A : w589644 K) (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ w632472 A e) : Prop where
  dim : v790910.dim A = g
  sg : w421579 Ω
  ker : j.ker ≤ w433119 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ w433119 g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    w236420 t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ w443008 Ω a)

structure w269095 (A : w589644 K) (X : Ab M e ε (Fin g)) (π : w811617 (Fin g) →+ v790910.w207321 A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ w829584 _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ w829584 _, π (m • l) = 0
  w069986 : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  w670872 : ∀ (γ : v419327 M) (σ : v419327 K), σ.1 = γ.1 → ∀ a a' : w811617 (Fin g), σ • π a = π a' → X.Φ γ a = a'
  w464246 : ∃ j, w062698 A X.Ω j ∧ ∀ a, w300491.map A e rfl (π a) = j (v382633 a)

end w357067.w664428

end

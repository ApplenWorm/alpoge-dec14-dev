import P.M77903
import P.M35247
import P.M35780

set_option autoImplicit false
noncomputable section
namespace w399838.w463310
open Matrix MvPolynomial w581521 w581521.w063846 v999912 Filter

def w607228 {s r : ℕ} (ζ : V s) (b : ℕ) (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, w417379 ζ b Q → (eval p Q = 0 ↔ eval p' Q = 0)) → p' ∈ S
def w685206 {D : w063846} (c : v783488.w122178 D) {r : ℕ} (θ : w295602 D.n ℝ → V r) (k : ℕ) (y : w295602 D.n ℝ) (J : Fin (c.N + 1) → Fin r) : ℂ :=
  w234091.v778588 c (fun i x => θ x (J i)) y ^ k
def w698470 (D : w063846) (e Ψ : w427199 D.n ℂ) : Prop := e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.w046811 D.y₀ = 0 ∧
  Ψ * ((w825663 D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.v132842 D.y₀)) = 1
structure w231743 {D : w063846} (C : D.v410370) (K : w240050.w151962 D) (M : ℕ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop where
  sz : w524132 b ∧ v721114 D.L b ∧ v080436 M b ∧ C.r 3 ≤ b ∧ C.r M ≤ b ∧ w239167 D K b
  wr : ∃ k ≤ b, v568754.w654877 D 3 (C.θ 3) k ∧ ∃ (t : ℂ) (Q : _ → MvPolynomial _ ℂ), 1 ≤ b * ‖t‖ ∧ ∀ J,
    (Q J).IsHomogeneous (k * (K.N + 1) + 1) ∧ w417379 ζ b (Q J) ∧ ∀ y ∈ D.X, w685206 K.tow122178 (C.θ 3) k y J = t * eval (C.θ 3 y) (Q J)
  ar : w276988.w923070 b C ∧ w276988.w178131 b C
  co : ∀ γ ∈ D.w499190 3, ∃ t, w421579 b t ∧ t⁻¹ * γ ∈ D.w499190 M
  w779923 : w607228 ζ b {p | ∃ u u', w547025 D.X (C.θ 3) (C.θ M) (u, u') ∧ p = Fin.append u u'}

def w925875 : Prop := ∀ D : w063846, ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, v565840 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ 65536 * v565840 D y (D.pm y *ᵥ e)
def w670544 : Prop := ∀ D, ∃ e Ψ, w698470 D e Ψ
def w199933 : Prop := ∀ (D : w063846) (C : D.v410370) K M s (ζ : V s) b b', w231743 C K M ζ b → A 3 b ≤ b' → w013798 D M (C.θ M) ζ b'
def w428408 : Prop := ∀ R, w524132 R → ∃ (ζ : ℂ) (N : ℕ), w123946 (A 1 R) ζ ∧ 0 < N ∧ N ≤ A 2 R ∧
  (∀ r (P : MvPolynomial (Fin r) ℂ), v071449 R P → w417379 ![ζ] (A 2 R) ((N : ℂ) • P)) ∧ ∀ r (S : Set (V r)), w671894 R (· ∈ S) → w607228 ![ζ] (A 3 R) S
def w222926 : Prop := ∀ (D : w063846) (C : D.v410370) (c : v783488.w122178 D) R b k (t : ℂ) (Q : _ → MvPolynomial _ ℂ), w524132 R → R ≤ b → C.r 3 ≤ b → k ≤ b →
  ‖D.y₀‖ ≤ R → w436018 ℂ R c.B → ‖C.θ 3 D.y₀‖ = 1 → w276988.w547436 R b C → w276988.w294715 b C →
  (∀ J, v071449 b (Q J) ∧ w685206 c (C.θ 3) k D.y₀ J = t * eval (C.θ 3 D.y₀) (Q J)) → 1 ≤ A 6 b * ‖t‖
def w550711 : Prop := ∀ (D : w063846) (C : D.v410370) M, 0 < M → 3 ∣ M → ∃ K s ζ b, w231743 C K M (s := s) ζ b

variable (F : ℕ → ℕ) (S : w911996)
def w095298 (P : ∀ D : w063846, D.v410370 → ℕ → ℕ → Prop) : Prop := ∀ D M R, w224615 D R → v080436 M R → P D (S.C D) M R
def w609263 : Prop := ∀ D R, w224615 D R → w561525.w161096 F D R ∧ w561525.v753664 F D (w561525.w890150 D) R
def w026662 : Prop := w095298 S fun D C M R => w561525.Val F D R (C.θ M)
def w108483 : Prop := w095298 S fun D C M R => ∀ (c : v783488.w122178 D), ∀ k ≤ R, w240050.w053045 M k (C.θ M) →
  w561525.w309431 D (w123946 (F R)) (k * (c.N + 1) + 1) (C.θ M) (w685206 c (C.θ M) k)
def w260610 : Prop := w095298 S fun _ C M R => ∃ K ζ, w123946 (F R) ζ ∧ ∃ b ≤ F R, w231743 C K M ![ζ] b
def w895796 : Prop := w265480 F → w451509 F S → w026662 (w733626 F) S
def w771932 : Prop := w265480 F → w451509 F S → w561525.w580855 F → w609263 F → w026662 F S → w108483 (w733626 (w733626 F)) S
def w807955 : Prop := w925875 → w670544 → w265480 F → w276988.w607295 F → w276988.w832119 F → w296383 (w733626 F)
def w851091 : Prop := w428408 → w222926 → w265480 F → w451509 F S → w108483 F S → w296383 F → w883958 F → w276988.w245590 F S → w276988.w878357 F S → w276988.w412175 F S → w276988.w174256 F S → w260610 (w733626 F) S
def w783755 : Prop := v999912.w424917 → w152322 → w199933 → w886645 F → (∀ D, w102596 (S.C D)) → w296383 F → w260610 F S → w883958 F → w604155 (w733626 F)
def w629973 : Prop := v999912.w424917 → w233269 → w199933 → w889083 → w550711 → w399838.F.w958894 → w581521.w112019 → w121733

end w399838.w463310

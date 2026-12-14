import P.M71329
import P.M52665
import P.M96979
import P.M52712

set_option autoImplicit false
noncomputable section
namespace w399838.w276988
open w581521 w581521.w063846 Matrix Complex Metric
open w964983 (w379299 v376252)
open H (w987572 v481252 w802580)
open v783488 (w122178)
open w810138 (w163463 w654877)
def w548387 : Prop := ∀ n R, w524132 R → n ≤ R → ∀ Q : w427199 n ℝ, Q.PosDef → ∃ (P : w473129 n) (χ : Fin n → ℝ), w654877 (1 / A 1 R) ((w163463 P.1)ᵀ * Q * w163463 P.1) χ
def w718370 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] R, w524132 R → Fintype.card κ ≤ R → ∀ (Q B P P' : Matrix κ κ ℝ) (Z : Matrix κ κ ℤ) χ (ν : ℝ),
  P * P' = 1 → w163463 Z = P' * B * P → w654877 (1 / R) (Pᵀ * Q * P) χ → Q.det ≠ 0 → Bᵀ * Q = Q * B → 0 < ν → (B * B).trace ≤ ν →
    ∀ i j, |(Z i j : ℝ)| ≤ A 1 R * ν
def w782901 : Prop := ∀ R (f : ℂ → ℂ) (s : ℝ), w524132 R → DifferentiableOn ℂ f (ball 0 (1 + 1 / R)) → (∀ q ∈ ball (0 : ℂ) (1 + 1 / R), ‖f q‖ ≤ R * s) →
  s ≤ R * ‖f 1‖ → ∃ ν ≤ R ^ 3, s * ν.factorial ≤ R ^ 5 * ‖iteratedDeriv ν f 0‖
section
variable (D : w063846) (R b : ℕ)
def w865836 : Set (w295602 D.n ℝ) := {y ∈ D.X | ‖y‖ ≤ b}
def v132842 {E : Type} [Norm E] (y : E) : ℝ := (b * (1 + ‖y‖)) ^ b
def w630828 (α : w427199 D.n ℚ) : Prop := D.v463352 D α ∧ w599178 b α
def w258795 : Prop := w580425 b (· ∈ w715738 D.L) ∧ w580425 b (· ∈ D.X) ∧ w580425 b (w379299 D) ∧ (w580425 b fun p : w295602 D.n ℂ × w295602 D.n ℝ × w295602 D.n ℝ => D.w062698 p.1 p.2.1 p.2.2) ∧
  (w580425 b fun p : w295602 D.n ℝ × w295602 D.n ℝ × w295602 D.n ℂ => p.1 ∈ D.X ∧ p.2.1 ∈ D.X ∧ p.2.2 = D.co p.1 p.2.1) ∧
  (w580425 b fun p : w427199 D.n ℂ × w295602 D.n ℝ × ℂ => p.2.1 ∈ D.X ∧ p.2.2 = D.w825404 p.1 p.2.1) ∧ w580425 b fun p : w295602 D.n ℝ × ℝ => p.1 ∈ D.X ∧ p.2 = v376252 D p.1
def w530392 : Prop := {z ∈ w715738 D.L | N.w456816 D z = N.w456816 D D.y₀}.ncard ≤ b
def w591472 : Prop := (∀ y ∈ D.X, ∃ P, D.v035323 P (1 / b) y) ∧ D.v035323 1 (1 / b) D.y₀ ∧
  (∀ P P' y, D.v035323 P (1 / R) y → D.v035323 P' (1 / R) y → w421579 b (P⁻¹ * P')) ∧ ∀ M, 0 < M → M ≤ R → ∃ f : w473129 D.n → Fin b,
    ∀ P P' y y', D.v035323 P (1 / R) y → D.v035323 P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.w499190 M
def w370135 : Prop := (∀ y ∈ D.X, ‖y‖ * v376252 D y ≤ b ∧ 1 ≤ v132842 b y * v376252 D y ∧ ‖D.co D.y₀ y‖ ≤ b) ∧
  ∀ g, w379299 D g → ∀ i j, |g i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖)
def w152828 : Prop := (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ b * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.w569409 y *ᵥ x)) ∧ (∀ i j, |D.w569409 y i j| ≤ b * (1 + ‖y‖) ^ 2) ∧
  ∀ a, N.v298013 D a → ∀ i j, |a i j| ≤ b * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧ ‖D.y₀‖ ≤ b ∧
    ∀ x : w295602 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ b * ‖D.pm D.y₀ *ᵥ v337716 x‖
def w151962 (c : w122178 D) : Prop := w436018 ℂ b c.B ∧ (∀ v (ρ : ℝ), 1 ≤ ρ → ball v ρ⁻¹ ⊆ c.Ω → ‖c.pt v‖ ≤ (b * ρ) ^ b) ∧ ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧ (∀ v ∈ closedBall (c.cd y) (v132842 b y)⁻¹, v ∈ c.Ω ∧
  ‖c.pt v - y‖ ≤ v132842 b y * ‖v - c.cd y‖) ∧ ∀ x ∈ D.X, ‖c.cd x - c.cd y‖ ≤ v132842 b y * ‖x - y‖
def w443625 : Prop := (∃ c, w151962 D b c) ∧ ∀ c : w122178 D, w436018 ℂ R c.B → w151962 D b c
def w845954 : Prop := ∃ e ≤ b, ∃ u : D.w499190 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ b ∧
  ∀ y ∈ D.X, ∀ γ : D.w499190 3, v376252 D (v089970 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def w815555 : Prop := ∀ (β : ℂ → w295602 D.n ℝ) z (r : ℝ), Set.MapsTo β (ball z r) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z r) → ∀ t ∈ ball z r, H.Eqv D ((r / (r - ‖t - z‖)) ^ b) (β z) (β t)
def w382068 : Prop := ∃ 𝒮 : Finset (w427199 D.n ℚ), 𝒮.card ≤ b ∧ (∀ P ∈ 𝒮, IsUnit P) ∧ ∀ (p N : ℕ) (a : w427199 D.n (w380013.w119390 p)), p.Prime →
  Lie.v298013 D.L a → w380013.w541669 N a → ∃ P ∈ 𝒮, ∃ d α, w933418.w940399 D D d α ∧ w380013.w541669 1 (a⁻¹ * w380013.w342685 p (α * P))
def w000629 : Prop := ∃ z ∈ w865836 D b, w436018 ℝ b z ∧ D.w107538 (D.v804134 z) = ⊥
def w379866 : Prop := ∃ a ≤ b, 0 < a ∧ ∀ x ∈ w865836 D R, ∀ Q : ℕ, 0 < Q → ∀ y ∈ D.X, ‖y - x‖ ≤ 1 / a →
  ∃ α, w630828 D ((b * Q) ^ b) α ∧ ‖y - v481252 D α x‖ ≤ 1 / Q
variable {D}
structure w779472 (a : D.w498032) : Prop where
  N : ∀ j i, |a.N j i| ≤ b
  K : ∃ ρ ≤ b, a.K = w865836 D ρ
  w779923 : ∃ π : Fin 5 → w427199 D.n ℚ, (∀ i, w599178 b (π i)) ∧ (∀ j, π 4 *ᵥ w684624 (a.N j) = w684624 (a.N j)) ∧ ∑ i, π i = 1 ∧
    (∀ i j, π i * π j = if i = j then π i else 0) ∧ ∀ s : ℚ, 0 < s → D.v463352 D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i)
structure w915899 (a : D.w498032) : Prop where
  tr : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -(1 / b : ℝ) ≤ (z j).im) → ∃ y, D.w062698 (a.w366591 z) x y ∧ ‖y‖ ≤ v132842 b z ∧
    ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ≤ v132842 b z ∧ 1 ≤ v132842 b z * ‖D.w825404 (D.e2 (a.w366591 z)) x‖
  ht : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.w062698 (a.w366591 fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧ ‖t‖ ≤ b * (1 + ‖y‖)
  sys : ∀ y ∈ D.X, ∀ γ, w323984 D.L D.y₀ γ → v089970 γ y ∈ a.set → ‖v089970 γ y‖ ≤ b * (1 + ‖y‖)
  w219048 : ∃ α, w630828 D b α ∧ ∀ y ∈ a.set, ‖v481252 D α y‖ ≤ b + ‖y‖ / R
  sh : ∀ ν : Fin a.m → ℚ, (∀ j, w123946 R (ν j)) → ∃ α, w630828 D b α ∧ ∀ z x y, D.w062698 (a.w366591 z) x y → D.w062698 (a.w366591 fun j => z j + ν j) x (v481252 D α y)
variable (D)
def w369950 : Prop := ∀ y, w583508 D R y → ∃ a : D.w498032, w779472 b a ∧ y ∈ a.set
def w758175 : Prop := ∀ y, w583508 D R y → ∀ γ, w323984 D.L D.y₀ γ → ‖y‖ ≤ b * (1 + ‖v089970 γ y‖)
def w614098 : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, ∃ a : D.w498032, w779472 b a ∧ v089970 γ y ∈ a.set
def w618328 : Prop := ∀ a : D.w498032, w779472 R a → w915899 R b a
def w312623 : Prop := ∀ k f (s : ℝ), D.w387038 3 k f → (∀ y ∈ w865836 D b, ‖f y‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * v132842 b y ^ (k + 1)
def w387735 : Prop := ∀ k ≤ R, ∀ f (s : ℝ), D.w387038 3 k f → ∀ x ∈ w865836 D R,
  (∀ α, w630828 D b α → ‖v481252 D α x - x‖ ≤ 1 / R → ‖f (v481252 D α x)‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * v132842 b y
def w100088 : Prop := ∀ k ≤ R, ∀ f (s : ℝ) (a : D.w498032), w779472 R a → D.w387038 3 k f → (∀ y ∈ D.X, ‖f y‖ ≤ s * v132842 R y) → ∀ x ∈ a.K, s ≤ R * ‖f x‖ →
  ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.w062698 (a.w366591 fun j => I * t j) x y →
    ∃ α, w630828 D b α ∧ s * Real.exp (-(b * (1 + ‖y‖))) ≤ ‖f (v481252 D α y)‖
variable {D} (C : D.v410370)
abbrev w644468 : w295602 D.n ℝ → ℝ := w987572 D (C.θ 3) (C.𝒯 3)
def w894518 : Prop := ∀ j ≤ R, ∀ (P : MvPolynomial (Fin (C.r 3)) ℂ) (s : ℝ), P.IsHomogeneous j →
  (∀ y ∈ w865836 D b, ‖P.eval (C.θ 3 y)‖ ≤ s) → ∀ x ∈ w865836 D R, ∀ y ∈ D.X, ‖P.eval (C.θ 3 y)‖ * ‖C.θ 3 x‖ ^ j ≤ b * s * ‖C.θ 3 y‖ ^ j
def w908354 : Prop := ∀ α, w630828 D R α → ∀ k ≤ R, w240050.w053045 3 k (C.θ 3) → ∀ y ∈ D.X,
  ‖C.θ 3 (v481252 D α y)‖ ^ 2 * v376252 D (v481252 D α y) ^ k ≤ b * (‖C.θ 3 y‖ ^ 2 * v376252 D y ^ k)
def w500229 : Prop := ∀ α, w630828 D R α → ∀ y ∈ D.X, (w644468 C (v481252 D α y) / b) ^ b ≤ w644468 C y
def w923070 : Prop := ∀ y ∈ D.X, ‖C.θ 3 y‖ ≤ v132842 b y ∧ 1 ≤ v132842 b y * ‖C.θ 3 y‖
def w670138 : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, ∃ a : D.w498032, w779472 b a ∧ v089970 γ y ∈ a.set ∧ w644468 C y ≤ b * Real.exp (-(‖v089970 γ y‖ / b))
def w294715 : Prop := ∀ y ∈ D.X, Real.exp (-(b * (1 + ‖y‖))) ≤ w644468 C y
def w547436 : Prop := ∀ c : w122178 D, w436018 ℂ R c.B → ∀ x ∈ w865836 D R, ∀ t i₀, w379299 D t → (∀ i, ‖w810138.F.v343061 (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) → C.θ 3 (t *ᵥ x) i₀ ≠ 0 →
  ∃ I : Fin c.N → _, (w644468 C (t *ᵥ x) / b) ^ b ≤ ‖(fderiv ℂ (fun v => w810138.F.v343061 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
def w178131 : Prop := ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ w644468 C y → ∃ γ ∈ D.w499190 3, ‖v089970 γ y‖ ≤ b * (1 + Y)
def w306430 : Prop := ∀ k, (∀ i, D.w387038 3 k (C.θ 3 · i)) → ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3,
  w644468 C y * ((1 + ‖v089970 γ y‖) * (1 + ‖C.θ 3 y‖ ^ 2 * v376252 D y ^ k)) ^ R ≤ b
def w680671 : Prop := ∃ q ≤ b, 0 < q ∧ ∀ m ≤ R, ∀ y ∈ D.X, ∃ α, w802580 D q α ∧ w644468 C y ≤ b * w644468 C (v481252 D α y) ^ m
def w664600 : Prop := ∀ c : w122178 D, w436018 ℂ R c.B → ∀ x ∈ w865836 D R, ∀ t r, w379299 D t → r = (w644468 C (t *ᵥ x) / b) ^ b →
  ∃ (i₀ : _) (I : Fin c.N → _), r ≤ 1 ∧ (∀ i, ‖w810138.F.v343061 (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => w810138.F.v343061 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd x) r) ∧
    (∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖w810138.F.v343061 (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => w810138.F.v343061 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
end
variable (F : ℕ → ℕ) (S : w911996)
def w139441 (P : w063846 → ℕ → ℕ → Prop) : Prop := ∀ D R b, w224615 D R → F R ≤ b → P D R b
def w189009 (P : ∀ {D : w063846}, ℕ → ℕ → D.v410370 → Prop) : Prop := w139441 F fun D R b => P R b (S.C D)
def w775187 := w139441 F fun D _ => w258795 D
def w280036 := w139441 F fun D _ => w530392 D
def w963937 := w139441 F w591472
def w226213 := w139441 F fun D _ => w152828 D
def w164282 := w139441 F fun D R b => w509102 D R b
def w033859 := w139441 F w369950
def w810902 := w139441 F w758175
def w731612 := w139441 F fun D _ => w370135 D
def w832119 := w139441 F w443625
def w795207 := w139441 F fun D _ => w845954 D
def w607295 := w139441 F fun D _ => w815555 D
def w587940 := w139441 F fun D _ => w382068 D
def w296332 := w139441 F fun D _ => w000629 D
def w904492 := w139441 F w379866
def w190024 := w139441 F fun D _ => w614098 D
def w240050 := w139441 F w618328
def w153551 := w139441 F fun D _ => w312623 D
def w176990 := w139441 F w387735
def w007594 := w139441 F w100088
def w720146 := w189009 F S w894518
def w678707 := w189009 F S w908354
def v931748 := w189009 F S w500229
def w245590 := w189009 F S fun _ => w923070
def w335341 := w189009 F S fun _ => w670138
def w174256 := w189009 F S fun _ => w294715
def w412175 := w189009 F S w547436
def w878357 := w189009 F S fun _ => w178131
def w066017 := w189009 F S w306430
def w355539 := w189009 F S w680671
def w633148 := w189009 F S w664600
theorem w139441.up {F F' P} (h : w139441 F P) (l : ∀ R, F R ≤ F' R) : w139441 F' P := fun D R b s k => h D R b s ((l R).trans k)

end w399838.w276988

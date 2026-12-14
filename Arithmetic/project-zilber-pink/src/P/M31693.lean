import P.M31363
import P.M76228

set_option autoImplicit false
noncomputable section
namespace w399838.v999912
open MvPolynomial Complex Matrix
open scoped Real Classical

abbrev V (a : ℕ) := Fin a → ℂ
abbrev w892880 (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def w544874 (ρ : ℝ) (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ < ρ}
def w231743 (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ 1}
section
variable {s a m r : ℕ} (ζ : V s) (R : ℕ)
def w417379 {κ : Type} (Q : MvPolynomial κ ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin s ⊕ κ) ℤ, w117227 R P ∧ Q = aeval (Sum.elim (fun i => C (ζ i)) X) P
structure w580223 (F : ℕ → ℕ) : Prop where
  w779923 : w265480 F
  up : s ≤ F 0 ∧ ∀ i, ‖ζ i‖ ≤ F 0
  lo : ∀ R (P : MvPolynomial (Fin s) ℤ), w117227 R P → aeval ζ P ≠ 0 → 1 ≤ F R * ‖aeval ζ P‖
def w822690 (S : Set (V a)) (f : V a → ℂ) : Prop :=
  ∃ Q : MvPolynomial (Option (Fin a)) ℂ, w417379 ζ R Q ∧ Q ≠ 0 ∧ ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0
def v921748 (S : Set (V a)) (f : V a → V m) (g : V a → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ R ∧ ∀ x ∈ S, g x = eval (f x) P
def w417231 (S : Set (V a)) (f : V a → V m) : Prop :=
  AnalyticOnNhd ℂ f S ∧ ∀ i j, v921748 R S f fun x => fderiv ℂ f x (Pi.single j 1) i
def w014574 (ρ : ℝ) (φ : V a → V r) : Prop := a ≤ R ∧ r ≤ R ∧ ∃ m ≤ R, ∃ f : V a → V m, w417231 R (w544874 ρ a) f ∧
  (∀ i, w822690 ζ R (w544874 ρ a) (f · i)) ∧ ∀ k, ∃ i, ∀ x ∈ w544874 ρ a, φ x k = f x i
def v476208 (ρ : ℝ) (φ : V a → V r) : Prop := w014574 ζ R ρ φ ∧ ∀ x ∈ w544874 ρ a, Function.Injective (fderiv ℂ φ x)
def w310941 (S : Set (V r)) (Q : ∀ a, (V a → V r) → Prop) : Prop := ∃ N ≤ R, ∃ (a : Fin N → ℕ) (φ : ∀ i, V (a i) → V r),
  (∀ i, v476208 ζ R 1000 (φ i) ∧ Q _ (φ i)) ∧ ∀ p ∈ S, ∃ i, ∃ x ∈ w231743 (a i), φ i x = p
def w388782 (a : ℕ) (φ : V a → V r) : Prop := ∀ Q : MvPolynomial (Fin r) ℂ, w417379 ζ R Q →
  (∀ x ∈ w544874 1000 a, eval (φ x) Q = 0) ∨ ∀ x ∈ w544874 1000 a, eval (φ x) Q ≠ 0
def mono (M : Matrix (Fin a) (Fin a) ℕ) (w : V a) : V a := fun j => ∏ i, w i ^ M j i
def v892529 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : Polynomial ℂ :=
  aeval (fun o => o.elim Polynomial.X fun i => Polynomial.C (p i)) Q
end
def w662836 (k : ℕ) (P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop) : Prop := ∀ s (ζ : V s) F R, w580223 ζ F → w524132 R → P ζ R (F^[k] R)

def w033972 : Prop := w662836 2 fun ζ R R' => ∀ a m ρ (g : V a → V m) (h : V a → ℂ) (Q : MvPolynomial (Option (Fin m)) ℂ), a ≤ R → m ≤ R →
  AnalyticOnNhd ℂ g (w544874 ρ a) → AnalyticOnNhd ℂ h (w544874 ρ a) → (∀ i, w822690 ζ R (w544874 ρ a) (g · i)) → w417379 ζ R Q →
  (∀ x ∈ w544874 ρ a, (v892529 Q (g x)).eval (h x) = 0) → (∃ x ∈ w544874 ρ a, v892529 Q (g x) ≠ 0) → w822690 ζ R' (w544874 ρ a) h
def w720146 : Prop := w662836 4 fun ζ R R' => ∀ a r ρ (φ : V a → V r), w014574 ζ R ρ φ → AnalyticOnNhd ℂ φ (w544874 ρ a) ∧
  (∀ R₁ ρ₁, R ≤ R₁ → ρ₁ ≤ ρ → w014574 ζ R₁ ρ₁ φ) ∧
  (∀ a' ρ' (ψ : V a' → V a), w014574 ζ R ρ' ψ → Set.MapsTo ψ (w544874 ρ' a') (w544874 ρ a) → w014574 ζ R' ρ' (φ ∘ ψ)) ∧
  (∀ r' (φ' : V a → V r'), w014574 ζ R ρ φ' → w014574 ζ R' ρ fun x => Fin.append (φ x) (φ' x)) ∧
  ∀ r' ≤ R, ∀ (h : V a → V r') (Q : Fin r' → MvPolynomial (Option (Fin r)) ℂ), AnalyticOnNhd ℂ h (w544874 ρ a) →
    (∀ i, w417379 ζ R (Q i) ∧ ∀ x ∈ w544874 ρ a, (v892529 (Q i) (φ x)).eval (h x i) = 0 ∧ (v892529 (Q i) (φ x)).derivative.eval (h x i) ≠ 0) →
      w014574 ζ R' ρ h
def w153551 : Prop := w662836 2 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (w544874 1000 a) → w822690 ζ R (w544874 1000 a) f →
  ∀ x ∈ w544874 900 a, ‖f x‖ * ∏ j, ‖x j‖ ^ R ≤ R'
def w466965 : Prop := w662836 3 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (w544874 1000 a) → w822690 ζ R (w544874 1000 a) f →
  (∀ x ∈ w544874 1000 a, f x ≠ 0) → ∃ α : Fin a → ℤ, (∀ j, |α j| ≤ R') ∧
    ∀ x ∈ w544874 800 a, ‖f x‖ ≤ R' * ∏ j, ‖x j‖ ^ α j ∧ ∏ j, ‖x j‖ ^ α j ≤ R' * ‖f x‖
def w770704 : Prop := ∀ a (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (w544874 3 a) → (∀ x ∈ w544874 3 a, ‖f x‖ ≤ B) →
  ∀ x ∈ w544874 2 a, ∀ y ∈ w544874 2 a, ‖f x - f y‖ ≤ a * B * ‖x - y‖
def w689938 : Prop := w662836 1 fun ζ R R' => ∀ a ≤ R, w310941 ζ R' (w231743 a) fun a' ψ =>
  Set.MapsTo ψ (w544874 1000 a') (w544874 (1 + 1 / R) a) ∧ ∀ x ∈ w544874 1000 a', ∀ y ∈ w544874 1000 a', ‖ψ x - ψ y‖ ≤ 1 / R
def w453838 : Prop := w662836 1 fun ζ R R' => ∀ a ≤ R, (∀ (M : Matrix (Fin a) (Fin a) ℕ) ρ, (∀ i j, M i j ≤ R) →
    (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 → v476208 ζ R' ρ (mono M)) ∧
  ∀ Γ : Finset (Fin a → ℤ), Γ.card ≤ R → (∀ γ ∈ Γ, ∀ j, |γ j| ≤ R) → ∃ 𝒜 : Finset (Matrix (Fin a) (Fin a) ℕ), 𝒜.card ≤ R' ∧
    (∀ M ∈ 𝒜, (∀ i j, M i j ≤ R') ∧ (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 ∧
      ∀ γ ∈ Γ, 0 ≤ γ ᵥ* M.map Nat.cast ∨ γ ᵥ* M.map Nat.cast ≤ 0) ∧ ∀ x ∈ w231743 a, ∃ M ∈ 𝒜, ∃ w ∈ w231743 a, mono M w = x
def w240200 : Prop := w662836 2 fun ζ R R' => ∀ r ≤ R, ∀ Q : MvPolynomial (Option (Fin r)) ℂ, w417379 ζ R Q → ∀ p p' : V r,
  (∀ P, w417379 ζ R' P → (eval p P = 0 ↔ eval p' P = 0)) →
    (v892529 Q p).degree = (v892529 Q p').degree ∧ (v892529 Q p).roots.toFinset.card = (v892529 Q p').roots.toFinset.card
def w057177 : Prop := ∀ (a d k : ℕ) (ρ : ℝ) (P : V a → Polynomial ℂ), 0 < ρ → (∀ i, AnalyticOnNhd ℂ (fun x => (P x).coeff i) (w544874 (ρ ^ d.factorial) a)) →
  (∀ x ∈ w544874 (ρ ^ d.factorial) a, (P x).degree = d ∧ (P x).roots.toFinset.card = k) → ∃ r : V a → V k, AnalyticOnNhd ℂ r (w544874 ρ a) ∧
    ∀ w ∈ w544874 ρ a, Function.Injective (r w) ∧ ∀ Y, (P (w ^ d.factorial)).eval Y = 0 ↔ Y ∈ Set.range (r w)
def w811979 : Prop := w662836 60 fun ζ R R' => ∀ a k (r : V a → V k), w014574 ζ R 1000 r → (∀ x ∈ w544874 1000 a, Function.Injective (r x)) →
  w310941 ζ R' {p : V (a + 1) | Fin.tail p ∈ w231743 a ∧ p 0 ∉ Set.range (r (Fin.tail p))} fun a' ψ =>
    ∀ w ∈ w544874 1000 a', Fin.tail (ψ w) ∈ w544874 1000 a ∧ ψ w 0 ∉ Set.range (r (Fin.tail (ψ w)))
def w710748 : Prop := ∀ s (ζ : V s) F R R₁ r, w580223 ζ F → w524132 R → r ≤ R → F^[5] R ≤ R₁ →
  w310941 ζ R₁ (Set.univ : Set (V r)) (w388782 ζ (F^[5] R)) → w310941 ζ (F^[110] R₁) (Set.univ : Set (V (r + 1))) (w388782 ζ R)
def w550986 : Prop := ∀ s (ζ : V s) F R r, w580223 ζ F → w524132 R → r ≤ R → w310941 ζ (F^[115 * r] R) (Set.univ : Set (V r)) (w388782 ζ R)
def w233269 : Prop := ∀ s (ζ : V s), ∃ F, w580223 ζ F
def w152322 : Prop := ∀ s (ζ : V s) R, w524132 R → s ≤ R → (∀ i, w123946 R (ζ i)) → w580223 ζ fun t => A 10 (t + R)

def w229600 (η : ℝ) (a : ℕ) : Set (V a) := {z | ∀ j, -η < (z j).im}
def w720778 (a : ℕ) : Set (V a) := {z | ∀ j, |(z j).re| < 1 ∧ -(1 / 4) < (z j).im}
def w221971 {a : ℕ} (z : V a) : V a := fun j => exp (2 * π * I * z j)
def w422446 (N : ℕ) (p : ℕ → Polynomial ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range N, (p i).eval z * iteratedDeriv i g z
def w018890 : Prop := ∀ n K : ℕ, ∃ p : ℕ → Polynomial ℂ, (∀ i, (p i).natDegree ≤ n) ∧
  (∀ q : Polynomial ℂ, q.natDegree < n → ∀ z, w422446 (n * (K + 2) + 1) p q.eval z = q.eval 0) ∧
  ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
    (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[n] g z = 0) →
    (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ n + 2 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
    ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖w422446 (n * (K + 2) + 1) p g z‖ ≤ w731930 3 (n + K + 9) * B ∧
      ‖deriv (w422446 (n * (K + 2) + 1) p g) z‖ ≤ w731930 3 (n + K + 9) * B * Real.exp (-π * z.im)
def w394847 : Prop := ∀ a L (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (w229600 (3 / 4) a) →
  (∀ z ∈ w229600 (3 / 4) a, ‖f z‖ ≤ B ∧ ∀ j, f (z + Pi.single j 1) = f z) → ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ a * L ∧
    ∀ z ∈ w229600 (1 / 2) a, ‖f z - eval (w221971 z) P‖ ≤ (9 * (L + 1)) ^ a * B / 2 ^ L
abbrev w290106 (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ
structure v974137 (R : ℕ) {a n q : ℕ} (G : V a → w290106 n q) (G' : V a → w290106 q n) (T : Fin a → w892880 n) : Prop where
  dim : a ≤ R ∧ n ≤ R ∧ q ≤ R
  w464246 : ∀ i k, AnalyticOnNhd ℂ (G · i k) (w229600 (3 / 4) a) ∧ AnalyticOnNhd ℂ (G' · k i) (w229600 (3 / 4) a)
  w317477 : ∀ j, (T j - 1) ^ 3 = 0 ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ i k, ‖T j i k‖ ≤ R
  w443008 : ∀ z ∈ w229600 (3 / 4) a, G z * G' z = 1 ∧ ∀ j, G (z + Pi.single j 1) = T j * G z ∧ G' (z + Pi.single j 1) * T j = G' z
  w779923 : ∀ z ∈ w229600 (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → ∀ i k,
    ‖G z i k‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1)) ∧ ‖G' z k i‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))
def w911996 (R : ℕ) {a n q m : ℕ} (f : V a → V m) (G : V a → w290106 n q) : Prop := ∀ j, ∃ Ω : V a → w892880 q,
  (∀ i k, v921748 R (w229600 (3 / 4) a) f (Ω · i k)) ∧ ∀ z ∈ w229600 (3 / 4) a, ∀ i k, fderiv ℂ (G · i k) z (Pi.single j 1) = (G z * Ω z : w290106 n q) i k
def w675701 : Prop := ∀ R a n q m (f : V a → V m) (G : V a → w290106 n q) G' T, w524132 R → v974137 R G G' T → w417231 R (w229600 (3 / 4) a) f → w911996 R f G →
  (∀ j, v921748 R (w229600 (3 / 4) a) f (· j) ∧ v921748 R (w229600 (3 / 4) a) f (w221971 · j) ∧ v921748 R (w229600 (3 / 4) a) f fun z => (w221971 z j)⁻¹) →
  ∃ B : V a → w290106 q n, (∀ i k, v921748 (A 1 R) (w229600 (3 / 4) a) f (B · i k)) ∧ ∀ z ∈ w720778 a, ∀ i k, ‖(G z * B z - 1 : w892880 n) i k‖ ≤ 1 / (2 * n) ∧
    ∀ j, ‖fderiv ℂ (fun w => (G w * B w : w892880 n) i k) z (Pi.single j 1)‖ ≤ A 1 R * Real.exp (-π * (z j).im)

end w399838.v999912

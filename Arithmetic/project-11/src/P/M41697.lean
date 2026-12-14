import P.M53904
import P.M71087
import P.M56484
import P.M71008
import P.M52671
import P.M58801

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace w439130.w564828
open w357961.w560388.w846893
open w357961.w080701 (w702044)

abbrev w937576 (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev w877358 (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def v489398 (r : ℕ) : Fin 3 → MvPolynomial (w937576 r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def v748800 (r : ℕ) (v : Fin 3) : MvPolynomial (w937576 r) ℤ :=
  v489398 r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def v485645 (r : ℕ) : ℕ → w877358 r → MvPolynomial (w937576 r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => v489398 r i.succ
  | _, _ => 1
def v495401 (r m D κ : ℕ) : ℕ → w877358 r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def w911179 {r : ℕ} (D N κ : ℕ) (τ : w937576 r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def w391297 (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def w096497 (D N : ℕ) : Submodule K (v129527 K (w158898 2 (m + 1))) :=
  w271546 p _ K 1 N ⊓ (⨅ i : Fin 2, w271546 p _ K (w502878 {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), w530030 p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def w392405 : v129527 K (w158898 2 (m + 1)) →ₐ[K] v129527 K fun _ : w937576 r => m + 1 :=
  ev K _ fun i => w317477 p (fun _ : w937576 r => m + 1) K (.inl i)
def w601466 : w300491 p (Fin 3) (v129527 K fun _ : w937576 r => m + 1) :=
  fun v => aeval (w317477 p (fun _ : w937576 r => m + 1) K) (v748800 r v)
def w174628 (D N κ k : ℕ) (τ : w937576 r → ℝ) : ℕ → Submodule K (v129527 K fun _ : w937576 r => m + 1) :=
  null p K (m + 1) k (w601466 p K r m) τ (w911179 D N κ τ)
    fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom K) (v485645 r j f)) ^ v495401 r m D κ j f
end Prime

def w838412 (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (w702044 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ w199037 p _ (w702044 p) h ∈ w096497 p (w702044 p) r m D N * w271546 p _ (w702044 p) 1 δ

def w834351 : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  w286904.w111917 3 m D i N T → w838412 r m D N (w846084.w858573 2 m N)

def w909268 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : w937576 r → ℝ) (γ : ℝ) (P : v129527 K (w158898 2 (m + 1))), P ∈ w271546 p _ K (fun i => τ (.inl i)) γ →
    w392405 p K r m P ∈ w271546 p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, w392405 p K r m (w199037 p _ K f) = w199037 p _ K (rename Sum.inl f)

def w596553 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : v129527 K (w158898 3 (m + 1)) →ₐ[K] v129527 K fun _ : w937576 r => m + 1,
    ψ (X (v514491 m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : v129527 K (w158898 3 (m + 1))), 0 ≤ γ → Q ∈ w271546 p _ K 1 γ → ψ Q ∈ w271546 p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : v129527 K (w158898 2 (m + 1)), w392405 p K r m P =
      ev K _ (w300491.map (ψ : _ →+* _) (w296434 p K m v (e + 1)) + Pi.single (![0, 1, 0] v) (w601466 p K r m v)) P

def w141026 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : v129527 K (w158898 2 (m + 1))), 0 ≤ γ → P ∈ w271546 p _ K 1 γ →
    ev K _ (w296434 p K m v e) P ∈ w271546 p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : v129527 K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ w271546 p _ K 1 γ →
    ev K _ (w601466 p K r m) Q ∈ w271546 p _ K 1 ((r ^ 2 + 1) * γ)

def w898583 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : v129527 K (w158898 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ w271546 p _ K 1 N → P ∈ w530030 p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → w392405 p K r m P ∈
    (Submodule.span K {w199037 p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ w783971 p K (m + 1) k (w601466 p K r m)) *
      w271546 p _ K 1 k

def w996287 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : w937576 r → ℝ), 1 ≤ m →
  2 * D ≤ N → w391297 r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ w096497 p K r m D N,
    w392405 p K r m P ∈ w174628 p K r m D N κ k τ 1

def w747859 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : w937576 r → ℝ), w838412 r m D N κ →
  1 ≤ m → 2 * D ≤ N → w391297 r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  w199037 p _ (w702044 p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ w174628 p (w702044 p) r m D N κ k τ 2

def w475321 : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (w351061.w856042 x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def w881079 : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, v665907 k Q J (v748800 r v)) ∧ ∀ j f, v665907 k Q J (v485645 r j f)

def w551207 (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def w177155 : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → w551207 j r m D N → w391297 r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (w351061.w856042 (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : w937576 r → ℤ) (τ : w937576 r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ w439130.v023688 (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (v748800 r v) = 0) ∧
    ∀ s < 2, (∀ f, v495401 r m D κ s f ≤ k ∧ 0 < eval z (v485645 r s f) ∧ w439130.v023688 (eval z (v485645 r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (v485645 r s f)) (eval z (v485645 r s f'))) ∧ 0 ≤ w911179 D N κ τ s ∧
      w911179 D N κ τ s + 1 / k ≤ ∑ f, v495401 r m D κ s f * (w439130.v023688 (eval z (v485645 r s f)) / (4 * Real.log c))

def w252312 (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (w351061.w856042 (a * b * c))

def w466079 : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → w551207 j r m D N → w391297 r N κ ≤ k →
  2 ≤ B → w838412 r m D N κ → v285448 (w937576 r) (Fin 3) (w877358 r) (m + 1) 2 k B B → w252312 j B

def w265599 : Prop := w286904.w506519 → w846084.w711835 → w834351
def w650546 : Prop := w596553 → w141026 → w898583
def w167634 : Prop := w909268 → w898583 → w996287
def w257367 : Prop := w909268 → w996287 → w747859
def w232470 : Prop := w475321 → w177155
def w001040 : Prop := w881079 → w177155 → w747859 → w466079

end w439130.w564828

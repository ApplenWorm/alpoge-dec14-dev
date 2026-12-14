import P.M86354
import P.M78864

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130
open scoped ENNReal

def w355209 (p : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) : ℕ := ∑ j : Fin (m + 1), p ^ (j : ℕ) * α j

def w424600 (p m : ℕ) (θ c : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin (m + 1) → ℕ, ENNReal.ofReal (Real.exp (-(c * w355209 p α / (θ * p ^ m))))

def w340040 : Prop := ∀ (p m : ℕ) (θ c : ℝ), 2 ≤ p → 0 < θ → 0 < c → w424600 p m θ 1 ≠ 0 ∧
    w424600 p m θ 1 ≠ ⊤ ∧
  w424600 p m θ c ≤ ENNReal.ofReal (Real.exp (2 * c / θ) / c ^ (m + 1)) * w424600 p m θ 1

def w849243 : Prop := ∀ (p N q b X m : ℕ) (θ : ℝ), 2 ≤ p → 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
    16 ≤ X →
  m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ → ∃ S : ℕ, (S : ℝ) ≤
      N * (m + 1) * (1 + 2 / X) * θ * p ^ m ∧
    q * ∑ i : Fin N, Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, w355209 p (a k) = S ∧
        (w355209 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} <
      Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, w355209 p (a k) = S}

def w722405 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q b X m : ℕ) (θ : ℝ)
    (w201609 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)), 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
             16 ≤ X →
    m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ →
    ∃ (P₀ : v129527 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧
        P₀ ∈ w548977 p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (m + 1) * (1 + 2 / X) * θ ∧ ∀ f i,
          ev K (fun _ : Fin N => m + 1) (w258180 p K m N (w201609 f)) P₀ ∈
        w360719 p (fun _ : Fin N => m + 1) K (w502878 {i}) ((m + 1) * (1 - 1 / X) * θ)

def w185718 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
      (N m r c : ℕ)
    (u : Fin N → ι) (W : w300491 p (Fin N) (v129527 K fun _ : ι => m + 1)) (Q : v129527 K fun _ : Fin N => m + 1)
    (γ : ℝ), m ≤ r →
    (∀ k, ∀ l < m + 1, (W k).coeff l ∈ w271546 p (fun _ : ι => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) →
    Q ∈ w271546 p (fun _ : Fin N => m + 1) K 1 γ →
        (∀ k, Q ∈ w360719 p (fun _ : Fin N => m + 1) K (w502878 {k}) c) →
    ∃ Q' ∈ w271546 p (fun _ : ι => m + 1) K 1 ((r + 1) * γ),
      ev K (fun _ : Fin N => m + 1) (fun k => w317477 p (fun _ : ι => m + 1) K (u k) ^ r * W k) Q =
        (∏ k, w199037 p (fun _ : ι => m + 1) K (X (u k)) ^ ((r - m) * c)) * Q'

def _root_.w403962.w560503.w551268 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r →
      ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p
        (u.coeff 0) ^ (r - m) * w988884 p r m u).coeff j

def w044932 : Prop := w551268 → w185718
def w889990 : Prop := w340040 → w849243
def w898942 : Prop := w849243 → w722405

end w403962.w560503.w338905

import P.M28530
import Q.M57844
import Q.M85062

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace w439130.E.v692232
open w357961.w560388.w846893

def w280026 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, w548559.v296260 (m := m) x (w548559.w544706 p)
        (fun a => w548559.v174850.wt (w548559.w587820 p i) a < l * T)
      + ∑ i : Fin n, w548559.v296260 (m := m) x (w548559.w544706 p)
          (fun a => (l + c) * T < w548559.v174850.wt (w548559.w587820 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, w548559.v296260 (m := m) x (w548559.w246166 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i,
              e i < w548559.v174850.wt (w548559.w961203 p i0) a))
    < w548559.v296260 (n := n) (m := m) x (w548559.w544706 p) (fun _ => True)

def w437758 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, w280026 n q (b + 1 + 2 * c') (w734432 b l) l
def w625959 : Prop := ∀ n q b c' : ℕ, w437758 n q b c'

def w784079 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T →
      ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P,
        w548559.v052606 B' m (l * T) ((l + c) * T) T P

def w837412 : Prop := ∀ n q c m l : ℕ, w280026 n (q + 1) c m l → w784079 n q c m l

def w215511 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ w516496 p K m r l T s

def w535304 : Prop := ∀ c m l : ℕ, w784079 2 3 c m l → w215511 (c + 2) m l

end w439130.E.v692232

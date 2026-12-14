import P.M46731
import P.M11504

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

def w338359 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → w488775 Q x w → w ≤ w' → w488775 Q x w'
def w606450 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [w488775 Q x w] [w488775 Q y w'],
    w488775 Q (x * y) (w + w')
def w459593 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [w488775 Q x w] [w488775 Q y w'],
    w488775 Q (x + y) (max w w' + 1)
def w499542 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [w488775 Q x w], w488775 Q (x ^ k) (k * w)
def w824647 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [w488775 Q x w], w488775 Q (√x) ((w + 1) / 2)
def w203290 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], w488775 Q (k : ℝ) k
def w057864 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q →
    (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, w488775 Q (f i) w) → w488775 Q (∑ i ∈ s, f i) (k + w)

def w702482 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.w953472 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.w953472 m' q'
def w457454 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.w953472 m q → S.w953472 m' q' → S.w953472 (m + m') fun P => q P ∧ q' P
def w077257 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {ι : Type}
    (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.w953472 m (r i)) → S.w953472 (s.card * m) fun P =>
      ∀ i ∈ s, r i P
def w874226 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (m : ℝ)
    (q : Nat.Primes → Prop),
  S.w953472 m q → m < S.W.card → ∃ P ∈ S.W, q P
def w354875 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n)
    (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.w953472 0 q
def w482867 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (f : Nat.Primes → ℝ)
    (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.w953472 (2 * T / ε) fun P => f P ≤ ε
def w070208 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (u : ℤ) (T : ℝ), u ≠ 0 →
    (|u| : ℝ) ≤ Real.exp T →
  S.w953472 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

def w487940 (M n : ℕ) : ℕ := max (max n 10) M
def w188202 (M n : ℕ) : ℕ := 17 * 1755 ^ n + w487940 M n + 5
def w333408 (n : ℕ) : ℕ := 1729 * 2 ^ n
def w355463 (M n : ℕ) : ℕ := max (w188202 M n * w333408 n) (10 * ((n + 4) * 10 + 21))
def w468998 (M n : ℕ) : ℕ := w355463 M n + 10 * (w188202 M n + 30) + w188202 M n * w333408 n

def w469415 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
    ∀ (a : σ × Fin n → ℝ≥0),
  w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
      ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : w080701.w090445 W n η Λ) (l : ℝ),
  𝒥.w576916 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ w080701.v579514 η x ≤ l) → 2 * k + 8 ≤ p →
  w151421 (w158275 𝒥) (∑ x ∈ Λ, w080701.lo η x ^ 2 * w080701.v489123 η) α γ a k
    (η * (n * ∑ x ∈ Λ, w080701.lo η x ^ 2 * w080701.v489123 η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def w535710 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (w473136 J : ℝ)

def w716541 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
    Nat.Prime).subtype Nat.Prime

namespace w178017
variable {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n)
def w690414 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def w676101 : ℝ := 3 / √W.t
def w513643 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def w302694 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def w721885 : ℝ := √(2 * n) * v066965 W.J * (w682037 W.b W.J : ℝ)
def w832852 (k : ℕ) (s : ℝ) : ℝ := v066965 W.J * (n * w927159 W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (w682037 W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end w178017

def w158987 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (w473136 J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((w716541 J) \ B).card ∧
    ∀ P ∈ w716541 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧
        Real.log (P : ℕ) ≤ 11 * Real.log J
def w166753 : Prop := w535710 → w158987

def w415911 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (b C : ℕ) (J t : ℝ),
    v037641 S b J t →
  w524132 n b C S.c₀ J t → S.w456622 ≤ 5 * J ^ 5 ∧ S.v159054 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.w176568 p ≤ S.lam / t ^ 6

def w564478 : Prop :=
  w338359 ∧ w606450 ∧ w459593 ∧ w499542 ∧ w824647 ∧ w203290 ∧ w057864 ∧
  w702482 ∧ w457454 ∧ w077257 ∧ w874226 ∧ w354875 ∧ w482867 ∧ w070208 ∧
  w415911

end w439130.E

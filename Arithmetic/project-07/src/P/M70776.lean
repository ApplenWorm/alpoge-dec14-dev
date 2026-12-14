import P.M46731
import P.M11504

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

def w338359 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → w488775 Q x w → w ≤ w' → w488775 Q x w'
def w606450 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [w488775 Q x w] [w488775 Q y w'], w488775 Q (x * y) (w + w')
def w459593 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [w488775 Q x w] [w488775 Q y w'], w488775 Q (x + y) (max w w' + 1)
def w499542 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [w488775 Q x w], w488775 Q (x ^ k) (k * w)
def w824647 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [w488775 Q x w], w488775 Q (√x) ((w + 1) / 2)
def w203290 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], w488775 Q (k : ℝ) k
def w057864 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, w488775 Q (f i) w) → w488775 Q (∑ i ∈ s, f i) (k + w)

def w702482 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.w953472 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.w953472 m' q'
def w457454 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.w953472 m q → S.w953472 m' q' → S.w953472 (m + m') fun P => q P ∧ q' P
def w077257 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.w953472 m (r i)) → S.w953472 (s.card * m) fun P => ∀ i ∈ s, r i P
def w874226 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (m : ℝ) (q : Nat.Primes → Prop),
  S.w953472 m q → m < S.W.card → ∃ P ∈ S.W, q P
def w354875 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.w953472 0 q
def w482867 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.w953472 (2 * T / ε) fun P => f P ≤ ε
def w070208 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.w953472 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

open Classical in
def w296785 {A : v746865} (d : v622112 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), w080701.w090445 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → w080701.v579514 ((Real.log J)⁻¹ ^ 2) l ≤ w080701.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        w080701.w090445 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').w576916 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → w080701.v322820 J z L →
        ∃ (y : A.M.F) (w757149 : Finset ℕ), A.w152852 y ∧ y.v463997 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * w080701.lo ((Real.log J)⁻¹ ^ 2) l *
            w080701.v489123 ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (w757149.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603), w369767 E →
            v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I →
            w080701.w631387 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.w420401 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

def w820553 : Prop := ∀ {A : v746865} (d : v622112 A) (c₀ : ℝ), d.w339979 c₀ → ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c →
  10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  w296785 d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J

def w854019 : Prop := ∀ {A : v746865} (d : v622112 A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ), d.w339979 c₀ → w524132 n b C c₀ J (Real.log J) →
  w296785 d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) n 10 2 b C J →
  ∃ W : w178017 d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀

def w487940 (M n : ℕ) : ℕ := max (max n 10) M
def w188202 (M n : ℕ) : ℕ := 17 * 1755 ^ n + w487940 M n + 5
def w333408 (n : ℕ) : ℕ := 1729 * 2 ^ n
def w355463 (M n : ℕ) : ℕ := max (w188202 M n * w333408 n) (10 * ((n + 4) * 10 + 21))

def w468998 (M n : ℕ) : ℕ := w355463 M n + 10 * (w188202 M n + 30) + w188202 M n * w333408 n
def w634755 (M n : ℕ) : ℕ := w468998 M n ^ 2 + 10 ^ 6 * (w487940 M n + 1) ^ 3 + w355463 M n + 11 * n + 20 + 10 ^ 30
def w756613 (M n : ℕ) : ℕ := 3 ^ w634755 M n

def w430242 : Prop := ∀ (M n : ℕ) (J : ℝ), (w756613 M n : ℝ) ≤ J → w744651 ≤ Real.log J ∧
  10 ^ 6 * ((w487940 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (w188202 M n * w333408 n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → w524132 n (w188202 M n) (w355463 M n) c₀ J (Real.log J)

def w009148 : Prop := ∀ {A : v746865} (d : v622112 A) (c₀ : ℝ) (M : ℕ), d.w339979 c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (w756613 M n : ℝ) ≤ J →
    ∃ W : w178017 d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = w188202 M n ∧ W.C = w355463 M n ∧ W ∈ {W : w178017 d n | w744651 ≤ W.t}

def w400157 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (w757149 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.w152852 y ∧ w904492.w327685 y ⌊W.t ^ (W.b + 5)⌋₊) ∧ w381683 d W.c₀ W.b W.C W.J (w927159 W.J W.Λ) W.ζ j z (w080701.v339805 z 0) y w757149 err

def w469415 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : w080701.w090445 W n η Λ) (l : ℝ),
  𝒥.w576916 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ w080701.v579514 η x ≤ l) → 2 * k + 8 ≤ p →
  w151421 (w158275 𝒥) (∑ x ∈ Λ, w080701.lo η x ^ 2 * w080701.v489123 η) α γ a k
    (η * (n * ∑ x ∈ Λ, w080701.lo η x ^ 2 * w080701.v489123 η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def w535710 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (w473136 J : ℝ)

def w392624 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n),
  ((w682037 W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ w927159 W.J W.Λ ∧ w927159 W.J W.Λ ≤ w560388.w262536 (v066965 W.J) W.Λ ∧
  w560388.w262536 (v066965 W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * w927159 W.J W.Λ ∧
  w560388.w262536 (v066965 W.J) W.Λ ≤ 2 / 5 * ((w682037 W.b W.J : ℕ) : ℝ) ^ 2

def w716541 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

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
    ∀ P ∈ w716541 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
def w166753 : Prop := w535710 → w158987

def w950883 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.w152852 y ∧ w904492.w327685 y W.w690414 ∧ d.D y ≤ (1 + W.w676101) * ((j : ℕ) + 1) * w927159 W.J W.Λ * z + W.w513643 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * w473136 W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ w716541 W.J, P ∉ B → ∃ E, w395727 ((P : ℕ) ^ n) (fun _ : Unit => w080701.v339805 z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.w420401 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.w302694
def w448445 : Prop := w400157 → w950883

def w785344 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n),
  (∀ P ∈ w716541 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    w151421 (W.ζ P) (w927159 W.J W.Λ) α γ a k (W.w832852 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.w832852 k s ∧ W.w832852 k s ≤ n * ((w682037 W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def w348057 : Prop := w469415 → w785344

def w669118 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n), ∀ P ∈ w716541 W.J,
  w216828 (W.ζ P) (w927159 W.J W.Λ) (w394330 W.J W.Λ) (w682037 W.b W.J) ∧
  w560388.v307400 (W.ζ' P) (w560388.w262536 (v066965 W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.w721885 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    w369767 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def w317744 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : w143928 d n, v037641 S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def w781066 : Prop := w158987 → w950883 → w785344 → w669118 → w392624 → w317744

def w415911 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (b C : ℕ) (J t : ℝ), v037641 S b J t →
  w524132 n b C S.c₀ J t → S.w456622 ≤ 5 * J ^ 5 ∧ S.v159054 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.w176568 p ≤ S.lam / t ^ 6

def w564478 : Prop :=
  w338359 ∧ w606450 ∧ w459593 ∧ w499542 ∧ w824647 ∧ w203290 ∧ w057864 ∧
  w702482 ∧ w457454 ∧ w077257 ∧ w874226 ∧ w354875 ∧ w482867 ∧ w070208 ∧
  w009148 ∧ w317744 ∧ w415911

end w439130.E

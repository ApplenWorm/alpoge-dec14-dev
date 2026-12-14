import P.M52416

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099
open w357961 w357961.w075803 w903466

def w306501 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (z : σ → ℝ) (π : ℝ),
    w931289 Z z π → w889322 S Z (π + ∑ α, 2 * Real.exp (n * S.w794754 - z α)) 0

def w014996 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    w889322 S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → w889322 S (w519805 Z α γ β χ) p (m + 2 * T)

def w841219 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → v936915) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    w889322 S Z p m → S.w953472 m' (fun P => Function.Surjective
            (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    w889322 S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

def v518328 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (y y' : A.M.F), S.w135607 y → S.w135607 y' →
    S.w953472 S.w456622 fun P => A.v345744 P y y' ≤ S.η ∧
      dist (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') ≤ S.v159054 ∧
      dist y y' ≤ dist (A.w420401 P y) (A.w420401 P y') + S.v159054 ∧
      w530770 (A.w420401 P y) (A.w420401 P y') ≤ w530770 y y' + S.v159054 ^ 2 / 2

def w922522 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      v936915) (P : Nat.Primes) (E E' : σ → w131897 → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → w395727 ((P : ℕ) ^ n) Z E p → w395727 ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.w176568 (p + p')

def w272088 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → w369767 (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = w113447 S a b ∧ w225675 (S.ζ P E a) = w113447 S a 0 ∧
      w530770 (S.ζ P E a) (S.ζ P E b) = w915440 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

def w736866 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    w113447 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

def w932966 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → v686540 (Z α) (z α) π → S.w004169 + π + p ≤ 1 / 2 →
    ∃ y, A.w152852 y ∧ w904492.w327685 y (⌈(ξ : ℝ) * S.w397178⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.w967804) ∧
      ∀ P ∈ S.W, ∀ E, w395727 ((P : ℕ) ^ n) Z E p →
        dist (A.w420401 P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.w176568 (S.w004169 + π + p)) + 2

def w570539 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ v686540 (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.w397178⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.w392597 → S.w004169 + π + p ≤ 1 / 2 →
    ∃ y, A.w152852 y ∧ w904492.w327685 y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ w858620 S z a ∧
      w710721 S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.w176568 (S.w004169 + π + p)) + Fintype.card (σ × Fin n) *
          (2 + S.v159054)) p
        (2 * w858620 S z a / S.η)

def w400738 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), w852154 S (fun P E => S.ζ P E a) ∧ w852154 S fun P E => S.ζ' P E a

def w422924 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), w674812 S Z w y e p m → e ≤
          e' → p' ≤ p → m ≤ m' → w674812 S Z w y e' p' m'

def w819009 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ), w674812 S Z w y e p m →
          w674812 S Z (fun P E => (w P E).w219048) y.w219048 e p m

def w273257 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ), w674812 S Z w y e p m → w852154 S w →
          (∀ α, Loc (Z α)) →
    S.w953472 m fun P => ∀ (g : w354531) E, w395727 ((P : ℕ) ^ n) (w060389 g Z) E p →
        dist (A.w420401 P (g • y)) (w P E) ≤ e

def w261835 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ) (g : w354531), w674812 S Z w y e p m →
          w852154 S w → (∀ α, Loc (Z α)) → w674812 S (w060389 g Z) w (g • y) e p m

def w392817 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → v936915) (π : ℝ),
          w674812 S Z w y e p m → w932892 Z Z' π → w674812 S Z' w y e (p - π) m

def w414601 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
          w674812 S Z w y e p m → dist y' y ≤ e' → w674812 S Z w y' (e + e') p m

def w547043 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ) (w' : w185028 A n σ) (e' : ℝ), w674812 S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, w369767 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        w674812 S Z w' y (e + e') p m

def w112248 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → v936915) (Y : τ → v936915) (v : w185028 A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    w674812 S Y v y e p m →
    S.w953472 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    w674812 S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

def w625698 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ) (w' : w185028 A n σ) (y' : A.M.F) (e' m' : ℝ),
    w674812 S Z w y e p m → w674812 S Z w' y' e' p m' → S.w135607 y → S.w135607 y' →
    w674812 S Z (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.v159054) p (m + m' + S.w456622)

def w433112 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ) (w' : w185028 A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    w674812 S Z w y e p m → w674812 S Z w' y' e' p m' → S.w135607 y → S.w135607 y' → w889322 S Z p m'' →
    m + m' + m'' + S.w456622 < S.W.card →
    ∃ P ∈ S.W, ∃ E, w369767 (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.v159054

def w283717 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    w710721 S Z a y e p m → w710721 S Z a y.w219048 e p m

def w874347 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → v936915) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    w710721 S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) →
        w710721 S Z a y e p m

def w981820 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, w499190 (fun j => a (α, j)) l ≤ w499190 (fun j => a (γ, j)) l) →
    (w710721 S Z a y e p m → w710721 S (w519805 Z α γ β χ) a y e p (m + 2 * T)) ∧
      (w710721 S (w519805 Z α γ β χ) a y e p m → w710721 S Z a y e p (m + 2 * T))

def w316548 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    w710721 S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    w710721 S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

def w728566 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    w710721 S Z a y e p m → w710721 S Z b y' e' p m' → S.w135607 y → S.w135607 y' →
    w710721 S Z (a + b) (y ⊞₂ y') (e + e' + S.v159054) p (m + m' + S.w456622)

def w127549 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    w710721 S Z a y e p m → w710721 S Z (ξ • a) (ξ • y) (ξ * e) p m

def w247881 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    w710721 S Z a y e p m → w710721 S Z b y' e' p m' → S.w135607 y → S.w135607 y' → w889322 S Z p m'' →
    m + m' + m'' + S.w456622 < S.W.card →
    |dist y y' - w113447 S a b| ≤ e + e' + S.v159054 ∧
      |w530770 y y' - w915440 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
               e * w113447 S b 0 + e' * w225675 y + S.v159054 ^ 2 / 2

def w147510 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (w568150 : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (w568150 P)) → (∀ P ∈ S.W, ∀ x, A.w420401 P (f x) = w568150 P (A.w420401 P x)) →
    w674812 S Z w y e p m → w674812 S Z (fun P E => w568150 P (w P E)) (f y) e p m

def w848598 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    w710721 S Z a y e p m → w710721 S Z b y' e' p m' → S.w135607 y → S.w135607 y' → w889322 S Z p m'' →
    m + m' + m'' + S.w456622 < S.W.card →
    |w530770 y.w219048 y'.w219048 - w915440 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
             e * w113447 S b 0 + e' * w225675 y + S.v159054 ^ 2 / 2 + e * e'

def w373029 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    w710721 S Z a y e p m → w889322 S Z p m'' → m + m'' < S.W.card →
    |w225675 y - w113447 S a 0| ≤ e ∧ |w225675 y.w219048 - w113447 S a 0| ≤ e ∧ |y.v463997| ≤ e

def w277867 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    w710721 S Z a y e p m → w674812 S Z (fun P E => S.ζ' P E a) y (e + S.w417174 * ∑ x, (a x : ℝ)) p m

def w988598 : Prop :=
  ∀ {A : v746865} (d : v622112 A) (y : A.M.F) (R : ℕ) (g : w354531), A.w152852 y → w904492.w327685 y R →
    A.w152852 (g • y) ∧ w904492.w327685 (g • y) R ∧ d.D (g • y) = d.D y

def w415136 : Prop :=
  ∀ {A : v746865} (d : v622112 A) (y : A.M.F) (R k : ℕ), A.w152852 y → w904492.w327685 y R →
    A.w152852 ((k : ℝ≥0) • y) ∧ w904492.w327685 ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

def w552555 : Prop :=
  w306501 ∧ w014996 ∧ w841219 ∧ v518328 ∧ w922522 ∧ w272088 ∧ w736866 ∧ w932966 ∧ w570539 ∧ w400738 ∧
  w422924 ∧ w819009 ∧ w273257 ∧ w261835 ∧ w392817 ∧ w414601 ∧ w547043 ∧ w112248 ∧ w625698 ∧
      w433112 ∧
  w283717 ∧ w874347 ∧ w981820 ∧ w316548 ∧ w728566 ∧ w127549 ∧ w247881 ∧ w373029 ∧ w277867 ∧
      w147510 ∧ w848598 ∧ w988598 ∧ w415136

def w900808 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → v936915) (z : σ → ℝ) (π : ℝ),
    v037641 S b J t → w524132 n b C S.c₀ J t → w931289 Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    w889322 S Z (π + J⁻¹) 0

def w161405 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → v936915) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    v037641 S b J t → w524132 n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ v686540 (Z α) (z α) π) → π ≤
            J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.w152852 y ∧ w904492.w327685 y ⌊t ^ (b + 16)⌋₊ ∧ S.w135607 y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, v296260 n S.κ (fun j => a (α, j)) * z α +
          (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      w710721 S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

def w125735 : Prop := w900808 ∧ w161405

end w439130.E.v208099

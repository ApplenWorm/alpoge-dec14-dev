import P.M54543

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466
open w357961.w560388 (w689164)

def v739701 : Prop := ∀ (A : v746865) (d : v622112 A) (k : ℕ) (E : w494126 A k), E.w932892 (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, w645948.w099884 E ℓ * Real.log ℓ ≤ w052118 d E

def w171972 : Prop := ∀ (A : v746865) (k : ℕ) (E : w494126 A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.w932892 ((s : ℚ), 1) →
  E.w915440 (j + 1) ≤ w373349 (w904492.w741098 !![1, -s; 0, 1] (j + 1))
    (w904492.w264436 fun i : Fin (j + 1) => (E.v892529 ((s : ℚ), 1)).step ((E.w492462 : ℝ) - j - (i : ℕ) * k))

def w534748 : Prop := ∀ (A : v746865) (k : ℕ) (E : w494126 A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.w932892 ((s : ℚ), 1) →
  (A.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.w857491 (((E.w492462 : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).w893878 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.v892529 ((s : ℚ), 1))).pt.1

def w667423 : Prop := ∀ (A : v746865) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), w904492.w327685 y R →
  (A.pl ℓ).T.v992012 ((A.pl ℓ).w893878 (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.w857491 (-((ξ : ℝ) * a)) (A.w199037 ℓ (y.step a)) ≤ ((A.pl ℓ).w893878 (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.w857491 (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).w893878 (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.w857491 (-((ξ : ℝ) * a)) (A.w199037 ℓ (y.step a))) G

def w790561 : Prop := ∀ (A : v746865) (_ : v622112 A) (k : ℕ) (E : w494126 A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.w932892 (0, 1) → E.w932892 ((s : ℚ), 1) →
  dist ((A.pl ℓ).v885041 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.v892529 (0, 1)))
    ((A.pl ℓ).v885041 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.v892529 ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.w492462 / k) * w645948.w099884 E ℓ

def w998768 : Prop := ∀ (A : v746865) (k : ℕ) (E : w494126 A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.w932892 (0, 1) → E.w932892 ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.w199037 ℓ ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j)))
    ((A.pl ℓ).T.w247121 ((G : ℝ) * padicValInt ℓ u) (A.w199037 ℓ ((E.v892529 ((s : ℚ), 1)).step ((E.w492462 : ℝ) - j - G * k)))) ≤
    A.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1))

def w930921 : Prop := ∀ (A : v746865) (d : v622112 A) (k : ℕ) (E : w494126 A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.w932892 (0, 1) → E.w932892 ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * w175802.w862484 A u G ((E.v892529 (0, 1)).step a) ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ w052118 d E

def v999912 : Prop := ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (g : w354531 v642603) (n : A.X q),
  (∀ T, A.w689796 q (w362792 A g T) (g • n) = A.w689796 q T n) ∧ (∀ T, A.v968609 T → w389865 d q (g • n) (w362792 A g T) = w389865 d q n T) ∧
  (∀ y, A.w152852 y → w781854 d q (g • n) (A.tow058570.v481252 g y) = w781854 d q n y) ∧
  ∀ y z, A.v345744 q (A.tow058570.v481252 g y) (A.tow058570.v481252 g z) = A.v345744 q y z

def w074002 : Prop := ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).w907786 n = 0 → (A.pl q).w907786 n' = 0 →
  (∀ T, |w389865 d q n T - w389865 d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |w781854 d q n y - w781854 d q n' y| ≤ Real.log q * (w225675 y.w219048 * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.w689796 q S n - A.w689796 q T n| ≤ √(w919496.v560712 S T) * dist n v887503.o) ∧
  (∀ y, A.w152852 y → -w781854 d q n y ≤ Real.log q * dist n v887503.o * w225675 y.w219048) ∧
  ∀ y w : A.M.F, w781854 d q ((A.pl q).v885041 w) y ≤ d.D y - Real.log q * w530770 y.w219048 w.w219048

def w561525 : Prop := ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (n : A.X q), (A.pl q).w907786 n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), w781854 d q n (c • w560912.v777704 T) = -(c * w389865 d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.w292158 C → 1 ≤ R → A.w152852 y → A.w152852 z → w904492.w327685 y R → w904492.w327685 z R →
    w781854 d q n (y ⊞₂ z) ≤ w781854 d q n y + w781854 d q n z + C * R * Real.log (2 * R)

def w276988 : Prop := ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.v968609 S → A.v968609 T →
  0 ≤ w628717 A q S T ∧ w389865 d q n S + w389865 d q n T + w628717 A q S T ≤ w389865 d q n (S ⊔ T) + w389865 d q n (S ⊓ T) + 4

def v206540 : Prop := ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).w907786 n = 0 → A.w152852 y → w904492.w327685 y R → 0 < L →
  A.w152852 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) ∧ w904492.w327685 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ w225675 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).w219048 ≤ w225675 y.w219048 ∧
  (∀ P, A.w420401 P (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) = w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) (A.w420401 P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    w781854 d q n (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) - w781854 d q n y ≤ L * w389865 d q n (y.step c)

def w811975 : Prop := ∀ (A : v746865) (_ : v622112 A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.v968609 U → A.v968609 U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → w175802.w862484 A m φ U U' ≤ w175802.w862484 A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    w175802.w862484 A m φ (U ⊔ U') V ≤ w175802.w862484 A m φ U V + w175802.w862484 A m φ U' V + w628717 A q U U' ∧
    w175802.w862484 A m φ V (U ⊓ U') ≤ w175802.w862484 A m φ V U + w175802.w862484 A m φ V U' + w628717 A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * w919496.rel U U' - w175802.w862484 A (m f) (φ f) U U') ≤ w628717 A q U U'

def w424436 : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : w689164 α, x.v783589 ok → w175802.w570545 x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : w689164 α, x.v783589 ok → x'.v783589 ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : w689164 α, x.v783589 ok → w175802.w570545 x ≤ N → -f (x.eval v) ≤ (3 * w175802.w570545 x - 2) * e) ∧
  ∀ x x' : w689164 α, x.v783589 ok → x'.v783589 ok → w175802.w570545 x + w175802.w570545 x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (w175802.w570545 x + w175802.w570545 x') * e

end w439130.E.v307400

import P.M45441
import P.M73340
import P.M62650
import P.M51952
import P.M90125
import P.M28661
import P.M84128
import P.M24585
import P.M99433

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w403962.w620020
open w357961 w357961.v746865 w903466

variable {A : v746865} (d : v622112 A)

def w653858 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ :=
  d.deg T + Real.log q * A.w689796 q T n

def w680012 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ :=
  d.D y - Real.log q * (A.pl q).b y n

def w695190 (A : v746865) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  w683092.w945147 A U U' - Real.log q * A.w640768 q U U'

def w453009 {k : ℕ} (E : w494126 A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.v892529 (0, 1)) + 186 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462)

abbrev w861925 (A : v746865) (g : w354531 v642603) (T : A.M.Sub Unit) : A.M.Sub Unit :=
  (A.act.hom g).app Unit T

def w299765 {A : v746865} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).v885041 x) - w530770 x.w219048 z.w219048

def w188713 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (k : ℕ) (E : w494126 A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
    (u : ℤ) ∣ s → E.w932892 (0, 1) → E.w932892 ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * w683092.w996999 A u G ((E.v892529 (0, 1)).step a) ((E.v892529 ((s : ℚ), 1)).step ((a : ℝ) -
          G * k)) ≤
        w453009 d E

def w729420 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (g : w354531 v642603) (n : A.X q),
    (∀ T, A.w689796 q (w861925 A g T) (g • n) = A.w689796 q T n) ∧
    (∀ T, A.v968609 T → w653858 d q (g • n) (w861925 A g T) = w653858 d q n T) ∧
    (∀ y, A.w152852 y → w680012 d q (g • n) (A.tow058570.v481252 g y) = w680012 d q n y) ∧
    ∀ y z, A.v345744 q (A.tow058570.v481252 g y) (A.tow058570.v481252 g z) = A.v345744 q y z

def w849715 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).w907786 n = 0 →
    (A.pl q).w907786 n' = 0 →
    (∀ T, |w653858 d q n T - w653858 d q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |w680012 d q n y - w680012 d q n' y| ≤ Real.log q * (w225675 y.w219048 * dist n n')) ∧
    (∀ S T : A.M.Sub Unit, |A.w689796 q S n - A.w689796 q T n| ≤ √(w919496.v560712 S T) * dist n v887503.o) ∧
    (∀ y, A.w152852 y → -w680012 d q n y ≤ Real.log q * dist n v887503.o * w225675 y.w219048) ∧
    ∀ y w : A.M.F, w680012 d q ((A.pl q).v885041 w) y ≤ d.D y - Real.log q * w530770 y.w219048 w.w219048

def w927053 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (n : A.X q), (A.pl q).w907786 n = 0 →
    (∀ (T : A.M.Sub Unit) (c : ℝ≥0),
      w680012 d q n (c • w560912.v777704 T) = -(c * w653858 d q n T)) ∧
    ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.w292158 C → 1 ≤ R → A.w152852 y → A.w152852 z → w904492.w327685 y R →
      w904492.w327685 z R →
      w680012 d q n (y ⊞₂ z) ≤
        w680012 d q n y + w680012 d q n z + C * R * Real.log (2 * R)

def w919065 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (n : A.X q)
    (S T : A.M.Sub Unit), A.v968609 S → A.v968609 T → 0 ≤ w695190 A q S T ∧
    w653858 d q n S + w653858 d q n T + w695190 A q S T ≤
      w653858 d q n (S ⊔ T) + w653858 d q n (S ⊓ T) + 4

def w632844 : Prop :=
  ∀ (A : v746865) (d : v622112 A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
    (A.pl q).w907786 n = 0 → A.w152852 y → w904492.w327685 y R → 0 < L →
    A.w152852 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) ∧
    w904492.w327685 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
    d.D (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
    w225675 (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y).w219048 ≤ w225675 y.w219048 ∧
    (∀ P, A.w420401 P (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) =
      w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) (A.w420401 P y)) ∧ ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
      w680012 d q n (w075803.w875043.w433116 (a : ℝ) (L : ℝ≥0) y) - w680012 d q n y ≤
        L * w653858 d q n (y.step c)

def w184243 : Prop :=
  ∀ (A : v746865) (_ : v622112 A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.v968609 U → A.v968609 U' →
    (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → w683092.w996999 A m φ U U' ≤ w683092.w996999
        A m φ' U U') ∧
    (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m → w683092.w996999 A m φ (U ⊔
        U') V ≤
          w683092.w996999 A m φ U V + w683092.w996999 A m φ U' V + w695190 A q U
              U' ∧
        w683092.w996999 A m φ V (U ⊓ U') ≤
          w683092.w996999 A m φ V U + w683092.w996999 A m φ V U' + w695190 A q U
              U') ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f) * φ f * w919496.rel U U' - w683092.w996999 A (m f) (φ f) U U') ≤
        w695190 A q U U'

def w789039 : Prop :=
  ∀ (A : v746865) (g : w354531 v642603) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
    w683092.w996999 A m φ (w861925 A g U) (w861925 A g U') = w683092.w996999
        A m φ U U'

def w663724 : Prop :=
  ∀ (A : v746865) (q : Nat.Primes) (x Θ T : A.M.F),
    (A.pl q).b T ((A.pl q).v885041 x) + w530770 T.w219048 Θ.w219048 - w225675 T.w219048 * √(2 * w299765 q Θ x) ≤
      (A.pl q).b T ((A.pl q).v885041 (x ⊞₂ Θ))

def w386450 : Prop :=
  ∀ (A : v746865) (_ : v622112 A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ)
    (m : ℝ≥0), A.w152852 w → A.w152852 Θ → w904492.w327685 w R → w904492.w327685 Θ R → 0 < N →
    w299765 q (m • Θ) (m • w) ≤ m * (A.v345744 q ((N : ℝ≥0) • w) Θ + m * w225675 Θ.w219048 ^ 2 / (2 * N))

structure w743350 : Prop where
  w382108 : w188713
  w096544 : w729420
  lipschitz : w849715
  w502595 : w927053
  w855317 : w919065
  w299195 : w632844
  w996999 : w184243
  w126103 : w789039
  w617739 : w663724
  w299765 : w386450

end w403962.w620020

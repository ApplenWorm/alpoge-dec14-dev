module

public import P.M33392

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

def w894435 (m : ℕ) : ℝ := m * Real.log (2 * m)
def w997575 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ := ∏ p : κ × ι, (t p.1 p.2).den
def w394675 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i => ((w997575 t : ℚ) * t k i).num
def w027489 {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop := ∀ k i, |(t k i : ℝ)| ≤ N
def w510657 {L : Type} [w694147 L] (y : w560912 L) (δ R : ℝ) : Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) : ℝ := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
def v385319 (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace v746865
variable (A : v746865)
def v345744 (ℓ : Nat.Primes) (y z : A.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.w199037 ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => A.w199037 ℓ (y.step a ⊓ z.step (c - a)))).toReal
def w689796 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) : ℝ :=
  (A.pl ℓ).T.w605439 (A.w199037 ℓ S) n.pt.1
def w729919 (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (n : A.X ℓ) : ℝ :=
  A.w884184 ℓ t S - A.w689796 ℓ S n + A.w689796 ℓ (v569334 t S) n + A.w689796 ℓ (w373349 t S) n
structure v001272 (A : v746865) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  w907786 : ∀ ℓ, (A.pl ℓ).w907786 (n ℓ) = 0
def w087282 (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) : ℝ :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))
def w464261 (u : ℤ) (y z : A.M.F) : ℝ := ∑ᶠ ℓ : Nat.Primes, A.w087282 ℓ u y z
structure w494126 (A : v746865) (k : ℕ) extends w904492.v999155 A.M k where
  w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = w837720 ℚ (w858857 v)
  one : ∀ v, (w858857 v).det = 1
  fin : ∀ v, A.w152852 (z v)
  H : ℕ
  bound : ∀ v, v232916 (w858857 v) ≤ H
variable {A}
def w494126.u {k} (E : w494126 A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.w858857 v 0 0 * p.1 + E.w858857 v 0 1 * p.2
def w494126.w540751 {k} (E : w494126 A k) (P : Nat.Primes) (E' : w904492.v999155 (A.res P).M k) : Prop :=
  (∀ v, E'.g v = w837720 _ (E.w858857 v)) ∧ (∀ v, E'.z v = A.w420401 P (E.z v)) ∧ E'.R = E.R
def v001272.triv (A : v746865) : v001272 A := ⟨∅, fun ℓ => (A.pl ℓ).v885041 0, fun ℓ => ((A.pl ℓ).w453492 0 0).2.1⟩
end v746865

namespace v622112
open v746865
variable {A : v746865} (d : v622112 A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
def w907786 (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (v569334 t S) - d.deg (v746865.w373349 t S) + A.v918804 t S
def w921249 (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.w907786 S (w394675 t) - w322504.w553964 (M := A.M) (S.map t) * Real.log (w997575 t)
def w592511 (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.w921249 (S₀ ⊓ S.v663963 t) t
def _root_.w357961.v746865.w258429 (z : A.M.F) (R : ℕ) : A.M.Sub (Fin (2 * R + 1)) :=
  w904492.w264436 fun i => z.step (((i : ℕ) : ℝ) - R)
def _root_.w357961.w872344 (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i => x ^ (((i : ℕ) : ℤ) - R)
def w731718 (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.w592511 (w258429 z R) (w872344 x R) (y.step i) -
    w322504.w553964 (y.step i) * (z.v463997 * Real.log |(x : ℝ)|))
def w733565 (ν : v001272 A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.w689796 ℓ S (ν.n ℓ)
def w664959 (ν : v001272 A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
def w354763 (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.v345744 ℓ y z

variable (C : ℝ)

def w461594 : Prop := ∀ (x : w142571 v642603) δ θ (h : 0 < δ) (a : ℝ≥0), x.v818032 →
  A.w152852 (((A.F x).v189190 δ θ h).v311397 a) ∧ d.D (((A.F x).v189190 δ θ h).v311397 a) ≤ C * (w225675 (A.F x) + δ)

def w292158 : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.w152852 y → A.w152852 z → w510657 y δ R → w510657 z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.w354763 y z

def w107430 : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset v642603) (g : w354531 v642603) (ν : v001272 A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) v887503.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.w152852 y → w904492.w327685 y R → -d.w664959 ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * w225675 y.w219048 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

def w279483 : Prop := ∀ {k} (E : w494126 A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.w932892 (v385319 p) →
  d.D (E.v892529 (v385319 p)) ≤ ∑ v, d.D (E.z v) + E.w492462 ^ 2 * ht p + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)

def _root_.w357961.w023137 (C : ℝ) (k R H : ℕ) : ℝ :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

def w801447 : Prop :=
  ∀ {k} (E : w494126 A k) (R : ℕ) (p : ℤ × ℤ) (ν : v001272 A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.w932892 (v385319 p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * w225675 (E.v892529 (v385319 p)).w219048 ^ 2 - ∑ v, d.w664959 ν (E.z v) - w023137 C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) - d.w664959 ν (E.v892529 (v385319 p))) ∧
    (∀ v, A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) ≤
      ht p * w225675 (E.z v).w219048 * w225675 (E.v892529 (v385319 p)).w219048 + w023137 C k R E.H) ∧
    ∀ v₀, E.w858857 v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * w225675 (E.v892529 (v385319 p)).w219048 ^ 2 - ∑ v, d.w664959 ν (E.z v) - w023137 C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) +
        d.w731718 (E.v892529 (v385319 p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.w664959 ν (E.v892529 (v385319 p))

def w908431 : Prop := ∀ {k} (E : w494126 A k), ∃ w336717 : Nat.Primes → ℝ, (∀ P, 0 ≤ w336717 P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, w336717 P * Real.log P ≤
    2 * E.w492462 * (∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462))) ∧
  ∀ P (E' : w904492.v999155 (A.res P).M k), E.w540751 P E' →
    (∀ (p : ℚ × ℚ) (p' : w637941 P × w637941 P), p ≠ 0 → p' ≠ 0 →
      w225675 ((E'.h (A.res P).mass).v892529 p') ^ 2 = w225675 ((E.h A.mass).v892529 p) ^ 2 + 2 * w336717 P) ∧
    ∀ p : ℤ × ℤ, E'.w932892 (p.1, p.2) →
      dist (A.w420401 P (E.v892529 (v385319 p))) (E'.v892529 (p.1, p.2)) ^ 2 ≤ 4 * E.w492462 * w336717 P

def w387067 {k} (E : w494126 A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.w492462 + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.w492462 + 1) ^ 2 * (Real.log (2 * E.H * (E.w492462 + 1)) + ht p))

def w666657 : Prop := ∀ {k} (E : w494126 A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.w152852 ((E.h A.mass).v892529 (v385319 p)) ∧ d.D ((E.h A.mass).v892529 (v385319 p)) ≤ d.w387067 C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.w387067 C E p) ∧
    ∀ P (E' : w904492.v999155 (A.res P).M k), E.w540751 P E' →
      dist (A.w420401 P ((E.h A.mass).v892529 (v385319 p))) ((E'.h (A.res P).mass).v892529 (p.1, p.2)) ^ 2 ≤ 4 * E.w492462 * err P

def w002778 : Prop := ∀ {k} (E : w494126 A k), E.w932892 (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.w932892 (u, 1) → A.w152852 z' → w904492.w327685 z' R' →
    padicValInt ℓ u * ((E.h A.mass).w625229 1 z' R' - z'.v463997 * ∑ v, (E.z v).v463997) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.v892529 (u, 1)) ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z'))

def w246758 : Prop :=
  ∀ (a b c : ℕ) (E : w904492.v999155 A.M 4) (R₀ R₁ : ℕ) (ν : v001272 A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.w152852 (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.w664959 ν (E.z 3) + A.w464261 a (E.z 3) (E.z 0) + A.w464261 b (E.z 3) (E.z 1) + A.w464261 c (E.z 3) (E.z 2) +
        d.w731718 (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * w225675 (E.z 3).w219048 * w225675 (E.v892529 (1, -1)).w219048 + 9 * R₁ ^ 2 * Real.log c +
        (d.w664959 ν (E.z 0) + d.w664959 ν (E.z 1) + d.w664959 ν (E.z 2)) - d.w664959 ν (E.v892529 (1, -1)) +
        C * E.w492462 ^ 3 * Real.log (2 * E.w492462)

structure w339979 : Prop where
  nonneg : 0 ≤ C
  w780036 : d.w461594 C
  box : d.w292158 C
  w965551 : d.w107430 C
  w688688 : d.w279483 C
  w720736 : d.w801447 C
  goodReduction : d.w908431 C
  node : d.w666657 C
  w161648 : d.w002778 C
  w621439 : d.w246758 C

def _root_.w357961.v746865.w493815 (A : v746865) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.w152852 (y J) ∧ w904492.w327685 (y J) (c * lam J)

structure w157387 (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : w694147 𝔏]
  v : w877358 𝔏
  cls : (ℕ → A.M.F) → w560912 𝔏
  mv : (ℕ → w354531 v642603) →* (v.T.tow738040.X ≃ᵢ v.T.tow738040.X)
  w430380 : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  w016508 : ∀ g n, v.w907786 (mv g n) = v.w907786 n
  w408598 : ∀ g, mv g v887503.o = v887503.o
  w814368 : ∀ c y z, A.w493815 lam c y → A.w493815 lam c z →
    Tendsto (fun J => w530770 (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (w530770 (cls y) (cls z)))
  w597634 : ∀ c y, A.w493815 lam c y → Tendsto (fun J => (y J).v463997 / lam J) 𝒰 (𝓝 (cls y).v463997)
  w815810 : ∀ c y z, A.w493815 lam c y → A.w493815 lam c z → cls (fun J => y J ⊞₂ z J) = cls y ⊞₂ cls z
  w723690 : ∀ c y z (ξ : ℝ≥0), A.w493815 lam c y → A.w493815 lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  w275783 : ∀ c y (g : ℕ → w354531 v642603), A.w493815 lam c y →
    v.v885041 (cls fun J => A.tow058570.v481252 (g J) (y J)) = mv g (v.v885041 (cls y))
  w115964 : ∀ c y (g : ℕ → w354531 v642603) n, A.w493815 lam c y →
    v.b (cls fun J => A.tow058570.v481252 (g J) (y J)) (mv g n) = v.b (cls y) n
  w348966 : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.w152852 (y J) ∧ A.w152852 (z J) ∧ w904492.w327685 (y J) (R' J) ∧ w904492.w327685 (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.w731718 (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.v885041 (ξ • cls z))))
  w677065 : ∀ c y z (κ : ℝ), A.w493815 lam c y → A.w493815 lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.w354763 (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.w907786 n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] w157387.rk

end v622112
end w357961

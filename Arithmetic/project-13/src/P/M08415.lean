import P.M08000

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w062986
  w357961.w560388.w846893.w458571 MvPolynomial

def w909264 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : w300491 p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (v236714 p dep c l i x) = w360443 c (dep l) (w474281 p i (z l)) x

def w173192 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), v908241 dep c K (w664217 p K z) = w888348 p dep c K z

def w149860 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : w300491 p ι K), c 0 = 1 → constantCoeff (v908241 dep c K y) = 1

def w895309 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : w300491 p ι K,
      gen dep K ν (v908241 dep c K y) =
        ev A dep (w300491.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, v236714 p dep c l i (ν l i))

def w610607 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), w653020 p c → ∀ N : ℝ, N ≤ p →
    ∃ π : v129527 K dep →ₗ[K] w461399 p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : v174850 dep | S (w775321 p a)}).map π =
        w181772 p dep K N (restrictSupport K {a : v174850 dep | ¬ S (w731930 p a)})) ∧
      ∀ (y : w300491 p ι K) (B M : Submodule K (v129527 K dep)), B.map π = w181772 p dep K N M →
        (B.map (LinearMap.mulLeft K (v908241 dep c K y))).map π =
          w181772 p dep K N (M.comap (v159054 dep K y).toLinearMap)

def w644234 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : v174850 (w088082 dep) →₀ E) (ht : w710721 p K t) (f : A →ₐ[K] E) (T : v129527 A (w088082 dep)),
    w653020 p c → (∀ I (β : v973332 dep), p ^ (D + β.1.2 + 1) ≤ w731930 p I β → t I = 0) → Function.Injective f →
    w190906 p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : w300491 p (v973332 dep) K, f (ev A (w088082 dep) (w300491.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : v973332 dep → ℕ → A) (M : ℕ), w036615 p (w002935 ht f) D n ∧ (∀ β : v973332 dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ x : w300491 p (v973332 dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (w474281 p i (x β))) (n β i))

def w793205 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : w889322 K A (v973332 dep → ℕ)) (D : ℕ)
  (n : v973332 dep → ℕ → A), w036615 p F D n → w653020 p c → ∀ (β : v973332 dep) (ξ : WittVector p K),
    w068427 c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0

def w189373 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : w889322 K A (v973332 dep → ℕ)) (D : ℕ)
  (n : v973332 dep → ℕ → A), w036615 p F D n → w653020 p c → ∀ (β : v973332 dep) (ξ : WittVector p K) (M : ℕ),
    D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (w474281 p i ξ)) (n β i)) *
        w068427 c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1),
        w360443 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (w474281 p (D + k) ξ)) (n β (D + k))

def w103597 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : w889322 K A (v973332 dep → ℕ)) (D : ℕ) (n : v973332 dep → ℕ → A), w036615 p F D n → w653020 p c →
    ∀ (y : w300491 p ι K) (x : w300491 p (v973332 dep) K),
      (∀ β : v973332 dep, w474281 p (D + β.1.2) (x β) = w474281 p (dep β.1.1 - 1) (y β.1.1)) →
      ev A dep (w300491.map (algebraMap K A) y) (w532367 p c D n) =
        ∏ β : v973332 dep, ∏ k ∈ Finset.range (β.1.2 + 1),
          w360443 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (w474281 p (D + k) (x β))) (n β (D + k))

def w794513 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : w889322 K A (v973332 dep → ℕ)) (D : ℕ) (n : v973332 dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A),
    w620892 p c F D n M ν → w036615 p F D n → w653020 p c → ∀ y : w300491 p ι K,
      ∏ β : v973332 dep, w360443 c (dep β.1.1) (WittVector.map (algebraMap K A) (w474281 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (w300491.map (algebraMap K A) y) (w532367 p c D n) ∈
        F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

def w994296 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), w653020 p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : v174850 (w088082 dep) →₀ E), w710721 p K t →
    (∀ I (β : v973332 dep), p ^ (D + β.1.2 + 1) ≤ w731930 p I β → t I = 0) →
    ∃ (ϱ : v129527 K dep →ₐ[K] E) (ν : v973332 dep → E), Lift p K D t (w888348 p dep c K) ϱ ν ∧
      ∀ (x : w300491 p (v973332 dep) K) (y : w300491 p ι K),
        (∀ β : v973332 dep, w474281 p (D + β.1.2) (x β) = w474281 p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ w189907 p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (v908241 dep c K y) - val t x * J ∈ w189907 p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

end w439130.w906888.w731238.w853034

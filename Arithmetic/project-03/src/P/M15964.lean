module
public import P.M52789
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

universe u

namespace w439130.w611278.v100749

open MvPolynomial TensorProduct w768258

def w246979 : Prop :=
  ∀ (ι : Type u) [LinearOrder ι] (M : Type u) [AddCommGroup M] (c : Finset ι → M),
    w103277 (w103277 c) = 0

def w555063 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → w529999 ι B),
    (w496534 n c → w496534 (n + 1) (w103277 c)) ∧
    (w614657 μ c → w614657 μ (w103277 c))

def w263774 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : w768258 ι B)
    (j n : ℕ) (m : ℤ) (c : Finset ι → Fin (C.rank (j + 1)) → w529999 ι B),
    (w496534 n c → w496534 n (C.w617093 j c)) ∧
    (w614657 (C.v387757 (j + 1) m) c →
      w614657 (C.v387757 j m) (C.w617093 j c))

def w111489 : Prop :=
  ∀ (ι B : Type u) [LinearOrder ι] [CommRing B] (C : w768258 ι B) (j : ℕ),
    (∀ c : Finset ι → Fin (C.rank (j + 1)) → w529999 ι B,
      C.w617093 j (w103277 c) = w103277 (C.w617093 j c)) ∧
    (∀ c : Finset ι → Fin (C.rank (j + 2)) → w529999 ι B, C.w617093 j (C.w617093 (j + 1) c) = 0) ∧
    (∀ c c' : Finset ι → Fin (C.rank (j + 1)) → w529999 ι B,
      C.w617093 j (c + c') = C.w617093 j c + C.w617093 j c')

def w319657 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → w529999 ι B),
    w103277 (w732006 vertex c) + w732006 vertex (w103277 c) = c

def w438482 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → w529999 ι B),
    w496534 n c → w614657 μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    w496534 (n - 1) (w732006 (w795137 i₀) c) ∧
      w614657 μ (w732006 (w795137 i₀) c)

def w159836 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → w529999 ι B),
    w496534 n c → w614657 μ c → w103277 c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, w496534 (n - 1) b ∧ w614657 μ b ∧ w103277 b = c

def w415480 : Prop :=
  w319657.{u} → w438482.{u} → w159836.{u}

def w199100 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : w768258 ι B) (j : ℕ)
    (J : Finset ι) (m : ℤ) (u : Fin (C.rank (j + 1)) → w529999 ι B),
    (∀ l, w964890 J (u l)) →
    (∀ k, w257541 (C.v387757 j m k) (((C.diff j).map (w663971 ι B)).mulVec u k)) →
    ∃ u' : Fin (C.rank (j + 1)) → w529999 ι B, (∀ l, w964890 J (u' l)) ∧
      (∀ l, w257541 (C.v387757 (j + 1) m l) (u' l)) ∧
      ((C.diff j).map (w663971 ι B)).mulVec u' = ((C.diff j).map (w663971 ι B)).mulVec u

def w044124 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : w768258 ι B) (j : ℕ) (d₀ : ℤ),
    C.w219418 j d₀ → ∀ (J : Finset ι), J.Nonempty → ∀ (m : ℤ)
    (w : Fin (C.rank (j + 1)) → w529999 ι B), (∀ l, w964890 J (w l)) →
    (∀ l, w257541 (C.v387757 (j + 1) m l) (w l)) →
    ((C.diff j).map (w663971 ι B)).mulVec w = 0 →
    ∃ u : Fin (C.rank (j + 2)) → w529999 ι B, (∀ l, w964890 J (u l)) ∧
      ((C.diff (j + 1)).map (w663971 ι B)).mulVec u = w

def w595709 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : w768258 ι B)
    (j n : ℕ) (m : ℤ) (e : Finset ι → Fin (C.rank (j + 1)) → w529999 ι B),
    w496534 n e → w614657 (C.v387757 j m) (C.w617093 j e) →
    ∃ e', w496534 n e' ∧ w614657 (C.v387757 (j + 1) m) e' ∧
      C.w617093 j e' = C.w617093 j e

def w417361 : Prop := w199100.{u} → w595709.{u}

def w796582 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : w768258 ι B)
    (j : ℕ) (d₀ : ℤ), C.w219418 j d₀ → ∀ (n : ℕ) (m : ℤ)
    (w : Finset ι → Fin (C.rank (j + 1)) → w529999 ι B), 1 ≤ n → w496534 n w →
    w614657 (C.v387757 (j + 1) m) w → C.w617093 j w = 0 →
    ∃ u, w496534 n u ∧ w614657 (C.v387757 (j + 2) m) u ∧ C.w617093 (j + 1) u = w

def w348211 : Prop :=
  w044124.{u} → w199100.{u} → w796582.{u}

def w093761 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : w768258 ι B) (q n : ℕ) (m d₀ : ℤ), n + 1 ≤ Fintype.card ι →
    (n + 2 ≤ Fintype.card ι → C.w219418 q d₀) →
    C.w063404 (q + 1) (n + 1) m → C.w063404 q n m

def w277007 : Prop :=
  w246979.{u} → w555063.{u} → w263774.{u} → w111489.{u} →
    w595709.{u} → w796582.{u} → w159836.{u} → w093761.{u}

def w400512 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : w768258 ι B) (n : ℕ) (m d₀ : ℤ), n ≤ Fintype.card ι →
    (∀ j, j + n + 2 ≤ Fintype.card ι → C.w219418 j d₀) →
    (∀ l, C.twist (Fintype.card ι - n) l < m + Fintype.card ι) →
    C.w063404 0 n m

def w271629 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : w768258 ι B) (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → C.w219418 j d₀) →
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, C.w063404 0 n m

def w437852 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : w768258 ι B), ∃ n₀ : ℤ, ∀ (B' : Type u) [CommRing B'] (φ : B →+* B') (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → (C.v288993 φ).w219418 j d₀) →
    ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, (C.v288993 φ).w063404 0 n m

def w005404 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : w768258 ι B) (j : ℕ) (d : ℤ),
    Module.Free B (C.w189907 j d) ∧ Module.Finite B (C.w189907 j d)

def w526297 : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : w768258 ι B)
    (j : ℕ) (d : ℤ), ∃ e : B' ⊗[B] C.w189907 j d ≃ₗ[B'] (C.v288993 (algebraMap B B')).w189907 j d,
    ∀ (x : C.w189907 j d) (l : Fin (C.rank j)),
      (e (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l)

def w452573 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : w768258 ι B) (j : ℕ),
    (∀ d, ∀ v ∈ C.w189907 (j + 1) d, (C.diff j).mulVec v ∈ C.w189907 j d) ∧
    ∀ d₀, C.w219418 j d₀ ↔ ∀ d, d₀ ≤ d → ∀ v ∈ C.w189907 (j + 1) d, (C.diff j).mulVec v = 0 →
      ∃ u ∈ C.w189907 (j + 2) d, (C.diff (j + 1)).mulVec u = v

def w324389 : Prop :=
  ∀ (B P Q R : Type u) [CommRing B] [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    [AddCommGroup R] [Module B R] (f : P →ₗ[B] Q) (g : Q →ₗ[B] R),
    LinearMap.range f = LinearMap.ker g → Module.Flat B Q → Module.Flat B R →
    Module.Flat B (R ⧸ LinearMap.range g) →
    Module.Flat B (Q ⧸ LinearMap.range f) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
        LinearMap.range (f.baseChange B') = LinearMap.ker (g.baseChange B')

def w385382 : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B']
    (C : w768258 ι B) (d₀ : ℤ) (k : ℕ), (∀ j < k, C.w219418 j d₀) →
    (∀ d, d₀ ≤ d → Module.Flat B (C.w582376 d)) →
    ∀ j < k, (C.v288993 (algebraMap B B')).w219418 j d₀

def w968203 : Prop :=
  w005404.{u} → w526297.{u} → w452573.{u} → w324389.{u} →
    w385382.{u}

def w196372 : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B'] [Module.Flat B B']
    (C : w768258 ι B) (j : ℕ) (d₀ : ℤ), C.w219418 j d₀ →
    (C.v288993 (algebraMap B B')).w219418 j d₀

def w190769 : Prop :=
  w526297.{u} → w452573.{u} → w196372.{u}

def w088468 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : w768258 ι B) (x : B) (d₀ : ℤ) (k : ℕ),
    x ∈ nonZeroDivisors B → (∀ d, d₀ ≤ d → ∀ y : C.w582376 d, x • y = 0 → y = 0) →
    (∀ j < k, C.w219418 j d₀) →
    ∀ j < k, (C.v288993 (Ideal.Quotient.mk (Ideal.span {x}))).w219418 j d₀

def w671414 : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : w768258 ι B)
    (d : ℤ), Nonempty ((C.v288993 (algebraMap B B')).w582376 d ≃ₗ[B'] B' ⊗[B] C.w582376 d)

def w963555 : Prop :=
  w526297.{u} → w452573.{u} → w671414.{u}

def w456541 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (C : w768258 ι B)
    (d : ℤ), Module.Flat B (C.w582376 d) →
    Module.Projective B (C.w582376 d) ∧ Module.Finite B (C.w582376 d)

def w761884 : Prop := w005404.{u} → w456541.{u}

def w647892 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (c : ℕ) (w525304 : Fin c → ℤ) (D' : Matrix (Fin b) (Fin c) (MvPolynomial ι B)),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = w525304 l - tb k ∧ (D' k l).IsHomogeneous n) ∧
      D * D' = 0 ∧ ∀ v, D.mulVec v = 0 → ∃ u, D'.mulVec u = v

def w754922 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (C : w768258 ι B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
      (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧ (∀ l, C.twist 1 l = tb (Fin.cast h₁ l)) ∧
      (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧ ∀ j d₀, C.w219418 j d₀

def w668255 : Prop := w647892.{u} → w754922.{u}

end w439130.w611278.v100749

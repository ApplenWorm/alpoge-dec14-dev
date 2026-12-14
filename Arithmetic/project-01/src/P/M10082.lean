module
public import P.M60335

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

def w226594 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K], Function.Injective (algebraMap R K) →
    ∀ h : R, h ≠ 0 → IsLocalization.Away h (v108557 K h) ∧ ∀ h', h' ∣ h → v108557 K h' ≤ v108557 K h

def w145729 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι),
    ∃ e : B ⊗[A] w667821 A y c ≃ₐ[B] w667821 B y c, ∀ t : w667821 A y c, (e ((1 : B) ⊗ₜ[A] t) : K) = t

def w361255 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    (∀ c, Algebra.Smooth A (w667821 A y c) → Algebra.Smooth B (w667821 B y c)) ∧
    (∀ (L : Type) [CommRing L] [Algebra A L] [Algebra B L] [IsScalarTower A B L],
      w844371 A L y → w844371 B L y) ∧
    ∀ (L : Type) [CommRing L] (c : ι) (x : B →+* L) (e : w667821 A y c →+* L),
      (∀ a, e (algebraMap A _ a) = x (algebraMap A B a)) →
        ∃ e' : w667821 B y c →+* L, ∀ b, e' (algebraMap B _ b) = x b

def w615826 : Prop := w145729 → w361255

def w399653 : Prop :=
  ∀ (A B K ι ν : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (g : ℕ) (y : ι → K)
    (P : w126505 A ν g y), ∃ P' : w126505 B ν g y,
      (∀ j f, P'.deriv j f = P.deriv j f) ∧ P'.w526046 = P.w526046 ∧ P'.volume = P.volume ∧
      (∀ E, P'.minor E = algebraMap A B (P.minor E)) ∧ ∀ c, P.v577474 c → P'.v577474 c

def w402732 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K),
    v064536 B y = w688765 A B y ∧ (w371276 A y → w371276 B y)

def w425408 : Prop :=
  ∀ (A B K ι J : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra B K] [IsScalarTower A B K] [Fintype J] (M : Submonoid A) [IsLocalization M B]
    (y : ι → K) (m : ℕ) (l : J → w189907 A y m →ₗ[A] A),
    (∃ s : J → w189907 A y m, ∀ t, t = ∑ j, l j t • s j) →
      ∃ l' : J → w189907 B y m →ₗ[B] B,
        (∀ j (t : K) (ht : t ∈ w189907 A y m), ∃ ht' : t ∈ w189907 B y m,
          l' j ⟨t, ht'⟩ = algebraMap A B (l j ⟨t, ht⟩)) ∧
        ∃ s : J → w189907 B y m, ∀ t, t = ∑ j, l' j t • s j

def w827255 : Prop :=
  ∀ (A B K ι : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [Finite ι] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m r : ℕ),
    Function.Injective (algebraMap A K) → Function.Injective (algebraMap B K) →
    Module.finrank A (w189907 A y m) = r → Module.rank B (w189907 B y m) ≤ r

def w555446 : Prop :=
  ∀ (A B σ : Type) [CommRing A] [CommRing B] [Algebra A B] [Fintype σ] [DecidableEq σ]
    (M : Submonoid A) [IsLocalization M B] (f : σ → A) (W : A), w114334 ℤ f W →
      Nonempty (w114334 ℤ (fun i => algebraMap A B (f i)) (algebraMap A B W))

end w439130.w611278.w141474

module
public import P.M87218

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

def w775085 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (i : F.Open) (E : Fin g → F.w400530) (h : R), h ≠ 0 → F.den i * F.minor E ∣ h →
      ∃ π : w689945 F (v108557 K h), π.base = E

def w022830 : Prop :=
  w226594 → w361255 → w399653 → w402732 → w425408 →
    w827255 → w555446 → w091295 → w775085

def w439989 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (k : Type) [Field k] (ρ : F.v760493 k) (i : F.Open) (h : R) (L : Type) [Field L]
    [Algebra ρ.Red L] [IsFractionRing ρ.Red L] [Algebra (v108557 K h) L], h ≠ 0 → F.den i ∣ h →
    (∀ r, algebraMap (v108557 K h) L (algebraMap R _ r) = algebraMap ρ.Red L (ρ.red r)) →
      w844371 (v108557 K h) L F.coord

def w451956 : Prop := w226594 → w361255 → w439989

def w168683 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (i : F.Open), ∃ m : ℕ, F.den i ^ m ∈ Ideal.span (Set.range F.minor)

def w204425 : Prop := w226594 → w168683

def w655131 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (k : Type) [Field k] (ρ : F.v760493 k) (L : Type) [Field L] [Algebra ρ.Red L]
    [IsFractionRing ρ.Red L] (z : L), (∀ i E, ρ.red (F.minor E) ≠ 0 → ∃ (n : ℕ) (w : ρ.Red),
      algebraMap ρ.Red L (ρ.red (F.den i * F.minor E)) ^ n * z = algebraMap ρ.Red L w) →
      ∃ w, algebraMap ρ.Red L w = z

def w073547 : Prop := w168683 → w655131

def w970832 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : w689945 F B), w479461 F B T → ∃ 𝒟 : w857924 F B T, π.w141924 𝒟

def w828302 : Prop :=
  w963287 → w749713 → w979054 → w891723 → w970832

def w481532 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : w689945 F B) (𝒟 : w857924 F B T), w479461 F B T → π.w141924 𝒟 →
      ∃ μ : w351196 𝒟, π.w367345 μ

def w346895 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : w689945 F B) (𝒟 : w857924 F B T) (μ : w351196 𝒟), w479461 F B T →
    π.w141924 𝒟 → π.w367345 μ → μ.v265048

def w473165 : Prop := w278623 → w346895

def w148409 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : w689945 F B) (𝒟 : w857924 F B T) (μ : w351196 𝒟),
    π.w141924 𝒟 → π.w367345 μ → ∀ (s : w189907 B F.coord F.order)
      (z : 𝒟.v124024 F.order), (z : T ⊗[B] w208618 B F.coord) =
        (1 : T) ⊗ₜ[B] w342159 B F.coord F.origin F.order s → ∀ E j l,
      μ.form (E, j, l) (𝒟.v690442 z) = algebraMap B T (π.form l
        ⟨_, π.w382116.w772129 F.w867504 E j F.origin s.2⟩)

def w251801 : Prop := w278623 → w148409

def w353139 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : w689945 F B) (𝒟 : w857924 F B T) (μ : w351196 𝒟), w479461 F B T →
    π.w141924 𝒟 → π.w367345 μ → μ.w003172 F.rank

def w595375 : Prop := w148409 → w353139

def w719242 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : w689945 F B) (𝒟 : w857924 F B T) (μ : w351196 𝒟), w479461 F B T →
    π.w141924 𝒟 → π.w367345 μ → ∀ (A : Type) [Field A] (x : T →+* A),
      (F.w757149 : A) ≠ 0 → (∃ e : 𝒟.w667821 𝒟.origin →+* A, ∀ w, e (algebraMap _ _ w) = x w) ∧
        ∃ β : Fin F.rank → Fin F.order → F.w069212,
          LinearIndependent A fun b => μ.v157218 x (𝒟.v690442 (μ.func (β b)))

def w638962 : Prop := w148409 → w146929 → w719242

end w439130.w611278.w141474

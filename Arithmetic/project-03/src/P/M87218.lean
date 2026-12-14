module
public import P.M50270
public import P.M10082
public import P.M06901

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

structure w689945 (F : w558219 R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K] where
  base : Fin g → F.w400530
  w382116 : w126505 B F.w400530 g F.coord
  deriv_eq : ∀ j f, w382116.deriv j f = F.deriv j f
  w877620 : w382116.w526046 = F.w526046
  w294797 : w382116.volume = F.volume
  w414413 : ∀ E, w382116.minor E = algebraMap R B (F.minor E)
  w401934 : IsUnit (w382116.minor base)
  injective : Function.Injective (algebraMap B K)
  smooth : ∀ c, Algebra.Smooth B (w667821 B F.coord c)
  faithful : ∀ c, w382116.v577474 c
  w582376 : w371276 B F.coord
  w018069 : ∀ (T : Type) [CommRing T] [Algebra B T] (q m : ℕ), F.order ≤ m →
    w365327 (w688765 B T F.coord) q m
  rank_le : Module.rank B (w189907 B F.coord F.order) ≤ (F.rank + 1 : ℕ)
  form : F.w042895 → w189907 B F.coord (F.order + 2) →ₗ[B] B
  w581860 : ∀ l γ, form l ⟨w383236 F.coord γ, w378628 _ _ _⟩ =
    algebraMap R B (F.w011551 l γ)
  w232816 : ∃ s : F.w042895 → w189907 B F.coord (F.order + 2), ∀ t, t = ∑ l, form l t • s l
  independent : ∀ (A : Type) [Field A] (x : B →+* A), (F.w757149 : A) ≠ 0 →
    ∃ β : Fin F.rank → Fin F.order → F.w069212,
      LinearIndependent A fun b (l : (Fin g → F.w400530) × Fin g × F.w042895) => x (form l.2.2
        ⟨_, w382116.w772129 F.w867504 l.1 l.2.1 F.origin
          (w378628 _ F.coord (β b))⟩)
  exists_point : ∀ (A : Type) [Field A] (x : B →+* A),
    ∃ e : w667821 B F.coord F.origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  w388459 : Algebra.FormallySmooth ℤ B
  w778950 : Algebra.FormallySmooth R B
  w802952 : ∀ f, w114334 ℤ (fun i => algebraMap R B (F.frame f i))
    (algebraMap R B (F.jacobian f))

variable (F : w558219 R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
  [CommRing T] [Algebra B T]

abbrev w857924 : Type := w194980 g F.order (F.order + 2) F.w069212 B (w208618 B F.coord) T
  (T ⊗[B] w208618 B F.coord)

abbrev w479461 : Prop := v407544 B T F.w867504 F.origin F.order

abbrev w191057 : F.w069212 → (T ⊗[B] w208618 B F.coord)ˣ :=
  w270602 B T F.w867504 F.origin

abbrev w811641 (m : ℕ) : T ⊗[B] w189907 B F.coord m →ₗ[T] T ⊗[B] w208618 B F.coord :=
  (w342159 B F.coord F.origin m).baseChange T

variable {F B T}

abbrev w351196 (𝒟 : w857924 F B T) : Type :=
  𝒟.w428298 (Fin F.order → F.w069212) ((Fin g → F.w400530) × Fin g × F.w042895)

namespace w689945

variable (π : w689945 F B)

def v668546 (i : Fin g) : B := w678951 (π.w382116.minor π.base) i

def v010477 (E : Fin g → F.w400530) (j i : Fin g) : B :=
  π.w382116.minor (Function.update E j (π.base i)) * π.v668546 i

def w141924 (𝒟 : w857924 F B T) : Prop :=
  𝒟.base = algebraMap B T ∧ (∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v) ∧
    𝒟.w360106 = w709580 B (w475831 B F.w867504 F.origin) ∧
    𝒟.w667821 = w709580 T (w191057 F B T) ∧
    (∀ c, 𝒟.pole c = ((w191057 F B T c)⁻¹ : (T ⊗[B] w208618 B F.coord)ˣ)) ∧
    𝒟.origin = F.origin ∧ ∀ i (v : w208618 B F.coord),
      algebraMap B K (π.v668546 i) * (𝒟.w452204 i v : K) = π.w382116.field π.base i v

def w367345 {𝒟 : w857924 F B T} (μ : w351196 𝒟) : Prop :=
  (∀ β, (μ.func β : T ⊗[B] w208618 B F.coord) = ∏ i, (w191057 F B T (β i) : T ⊗[B] _)) ∧
    ∀ E j l (ω : 𝒟.w382262) (t : T ⊗[B] w189907 B F.coord (F.order + 2)),
      algebraMap B T (π.w382116.minor π.base) • w811641 F B T _ t =
        ∑ i, algebraMap B T (π.v010477 E j i) • (ω : Fin g → T ⊗[B] w208618 B F.coord) i →
      μ.form (E, j, l) ω = w811071 B T (π.form l) t

end w689945

def w518590 {𝒟 : w857924 F B T} (Γ : 𝒟.v700250) : Prop :=
  (∀ (d : ℤ) b, b ∈ Γ.w187836 d ↔ F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b) ∧
    ∀ (d : ℤ) (v : w208618 B F.coord), v ∈ Γ.degree d ↔ F.scale v = 2 ^ d * (v : K)

variable (F) in
def w924379 (i : Fin g) : ℤ :=
  if (i : ℕ) = 0 then F.w463037 + (g - 1 : ℤ) * F.w719261 else -F.w719261

end w439130.w611278.w141474

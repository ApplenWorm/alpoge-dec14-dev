import P.M56556
import P.M83913
import P.M16617

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w494574.v211053
open v746865
open w541206.v476208 (v174840)

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : Subalgebra F F⸨X⸩}

def w856400 {A' : Subalgebra L L⸨X⸩} (j : A →+* A') : Prop :=
  (∀ f, (j f).1 = f.1.map (algebraMap F L)) ∧ Submodule.span L (Set.range j) = ⊤

def w886879 (g : ℕ) (w : AbsoluteValue F ℝ) (ι : A →ₐ[F] F⸨X⸩) (μ : F) {O : Subring F} (B : Subalgebra O A) : Prop :=
  w374000 g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧ (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧
    Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def w492251 {R : Type} [CommRing R] [Algebra F R] {n : ℕ} (χ : Fin n → R →ₐ[F] L) (B : Set R) (v : L → ℝ) : Prop :=
  ∀ i, (∀ f ∈ B, v (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, v (χ i f - χ j f) = 1
end

def v938478 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (A : Subalgebra F F⸨X⸩),
  (∃ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), w856400 j) ∧ ∀ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'),
    w856400 j → (∀ (ι : Type) (b : ι → A), LinearIndependent F b → LinearIndependent L (j ∘ b)) ∧
      ∀ (T : Type) [CommRing T] [Algebra L T] (φ : A →+* T),
        (∀ c, φ (algebraMap F A c) = algebraMap L T (algebraMap F L c)) → ∃ φ' : A' →ₐ[L] T, ∀ f, φ' (j f) = φ f

def w511961 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), w856400 j → w742906 g A → w742906 g A'

def w491583 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A') (w : FinitePlace F) (v : FinitePlace L) ι μ
  (O : Subring F) (B : Subalgebra O A), 0 < g → w856400 j → w742906 g A → v ∈ v834982 L {w} →
  w886879 g w.1 ι μ B → ∃ (ι' : A' →ₐ[L] L⸨X⸩) (O' : Subring L) (B' : Subalgebra O' A'),
    w886879 g v.1 ι' (algebraMap F L μ) B' ∧ (B' : Set A') = Submodule.span O' (j '' B)

def w758326 : Prop := ∀ (F : Type) [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (I : Ideal A), w742906 g A →
  I ≠ ⊥ → Module.Finite F (A ⧸ I)

def v900361 : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (I : Ideal R),
  I.IsRadical → Module.Finite F (R ⧸ I) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
    (χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L), IsGalois F L ∧ finrank F L ≤ (finrank F (R ⧸ I)).factorial ∧
      Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧ ∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧
        ((∀ i f, σ (χ i f) = χ i f) → σ = 1)

def w896812 : Prop := ∀ (F L R : Type) [Field F] [Field L] [NumberField L] [Algebra F L] [CommRing R]
  [Algebra F R] (n : ℕ) (I : Ideal R) (χ : Fin n → R →ₐ[F] L) (v : FinitePlace L) (O : Subring F) (B : Subalgebra O R),
  (∀ a ∈ O, v (algebraMap F L a) ≤ 1) → Submodule.span F (B : Set R) = ⊤ → Module.Finite O (B ⧸ I.comap B.val) →
  Algebra.FormallyUnramified O (B ⧸ I.comap B.val) → Function.Injective χ → (∀ i, ∀ f ∈ I, χ i f = 0) →
    w492251 χ B v

def w872327 : Prop := ∀ (F L R : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] [CommRing R] [Algebra F R] (n : ℕ) (χ : Fin n → R →ₐ[F] L) (B : Set R) (w : FinitePlace F),
  (∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧ ((∀ i f, σ (χ i f) = χ i f) → σ = 1)) →
  (∀ v ∈ v834982 L {w}, w492251 χ B v) → Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def w634705 : Prop := ∀ (F L E : Type) [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E] [Algebra F E]
  [IsScalarTower F L E] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A')
  (χ : Fin n → A →ₐ[F] E) (χ' : Fin n → A' →ₐ[L] L) (v : AbsoluteValue E ℝ) ι' μ, w856400 j →
  (∀ i f, χ i f = algebraMap L E (χ' i (j f))) → w405005 g χ' v ι' μ → ∃ ι, w206849 g χ v ι μ

def w925072 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → 0 ≤ B →
  w820005 g n (r * n.factorial) ε B → w905256 g n r ε (B + 2 * r * n.factorial)

def w101268 : Prop := v174840 → v938478 → w511961
def w770645 : Prop := v174840 → w920195 → v938478 → w491583
def w972593 : Prop := v174840 → w758326
def w224912 : Prop := w920195 → w754696 → v938478 → w511961 → w491583 → w758326 →
  v900361 → w896812 → w872327 → w634705 → w925072

theorem w533964 (ext : v938478) (w482450 : w101268) (model : w770645) (w479348 : w972593)
    (split : v900361) (w560302 : w896812) (w595605 : w872327) (w739387 : w634705)
    (last : w224912) (c : v174840) (w903181 : w920195) (w023846 : w754696) : w925072 :=
  last w903181 w023846 ext (w482450 c ext) (model c w903181 ext) (w479348 c) split w560302 w595605 w739387

end w439130.w705092.w494574.v211053

import P.M37681
import P.M83574

noncomputable section
namespace w439130.w285463
open w705092 Module IntermediateField NumberField
open scoped LaurentSeries

section
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def v510282 : Prop := ∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K

def w199692 : Prop := v510282 k K ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def w097822 : Submodule k Ω[K⁄k] := ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O), w334086 k O

def w683356 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

end

def w877088 {F : Type} [Field F] {C : w285463 F} (x : C.v294081) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ w461946 x.v903378

def w731238 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : w285463 F), w199692 F C.field ∧
  C.w382262 = w097822 F C.field ∧ w782387 F C.field C.w236986 ∧
    ∃ e : C.v294081 ≃ w683356 F C.field, ∀ x, (e x).1.toSubring = w461946 x.v903378

def w328135 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : w285463 F),
  (∀ x : C.v294081, ∃ j, w877088 x j) ∧ (∀ j : C.field →ₐ[F] F⸨X⸩, (∃ t, (j t).order = 1) → ∃ x, w877088 x j) ∧
    ∀ x : C.v294081, ∃ U : C.X.Opens, (U : Set C.X) = {x.v903378}ᶜ ∧
      ∀ j, w877088 x j → (w801563 j : Set F⸨X⸩) = j '' v124024 U

def w624042 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (C.v718286 O ↔ w130293 C.field C.w236986 w.1)

def w935062 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K], w199692 F K →
  ∃ C : w285463 F, Nonempty (C.field ≃ₐ[F] K)

def w293251 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : w285463 F) (x : C.v294081) (j : C.field →ₐ[F] F⸨X⸩)
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))), finrank ℚ F ≤ r → C.w236986 = g → w877088 x j →
  C.w392824 S → ∀ m : ℕ, 0 < m → w831770 m (v973109 (w801563 j) E) (m * finrank F E *
    ((1 + ε) * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + B))

end w439130.w285463

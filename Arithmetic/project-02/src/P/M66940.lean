import P.M49747
import P.M14599

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w494574.v383891
open w541206 (w371391 v804745)
open w541206.v476208 (v174840)
open w738162 (w060579 w209100 w973381 w225677 w098607 w338152 w262670)

def w772794 : Prop := ∀ (E : Type) [Field E] (S : Subring E) (k : ℕ) (u : E⸨X⸩), w371391 k u → v804745 S u →
  v804745 S u⁻¹

def v462320 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), w405005 g χ v ι μ →
  w939771 m χ η → w374000 g v ι μ ∧ ∃ (y : E⸨X⸩) (a : Fin n → E) (N : ℕ), w371391 (2 * g) y ∧
    v804745 {b | v b ≤ 1} y ∧ (∀ i, v (a i) ≤ 1) ∧ ∀ Ψ : F⸨X⸩ →+* E⸨X⸩, (∀ b : A, Ψ b.1 = ι b) →
      (∏ i, (y - algebraMap E _ (a i))) ^ N * Ψ η ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
        (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1))

def w567539 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g n m : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
  (η : F⸨X⸩), 0 < g → 0 < m → w060579 g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → w405005 g χ w.1 ι μ →
    w939771 m χ η → w947869 m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def w404460 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → w060579 g A →
  w405005 g χ (InfinitePlace.mk σ).1 ι μ → w939771 m χ η → w681354 m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def w392177 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g n : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F), w060579 g A → w060579 g (v973109 A E) ∧
    ∃ χ' : Fin n → v973109 A E →ₐ[E] E, w262729 χ χ' ∧
      ∀ h : ℝ, w061031 g χ h → w061031 g χ' (finrank F E * h)

def w006172 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (h : ℝ), 0 < g → 0 < m → w060579 g A → w061031 g χ h →
    w375980 m χ (m * (h + 4 * finrank ℚ F))

def w124142 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → w820005 g n r ε B → w602307 g n r ε (B + 4 * r)

def w356721 : Prop := ∀ (g r : ℕ) (ε B : ℝ), w602307 g 0 r ε B → w466439 g r ε B

def w228197 : Prop := w209100 → w973381 → w772794 → v462320 → w567539

def w746289 : Prop := w209100 → w225677 → w098607 → w338152 → v462320 → w404460

def w910617 : Prop := v174840 → w262670 → w392177

def w825499 : Prop := w262670 → w567539 → w404460 → w006172

def w046057 : Prop := w392177 → w006172 → w124142

structure w836271 : Prop where
  w949876 : w772794
  clear : v462320
  w543430 : w228197
  w572249 : w746289
  w023574 : w910617
  w105203 : w825499
  w087342 : w046057
  w704564 : w356721

theorem w836271.top (h : w836271) (cells : v174840) (pull : w209100) (w827627 : w973381) (convergent : w225677)
    (w104849 : w098607) (w453110 : w338152) (w683356 : w262670) : w124142 ∧ w356721 := by
  have w949876 : w772794 := h.w949876
  have clear : v462320 := h.clear
  have w543430 : w567539 := h.w543430 pull w827627 w949876 clear
  have w572249 : w404460 := h.w572249 pull convergent w104849 w453110 clear
  have w023574 : w392177 := h.w023574 cells w683356
  have w105203 : w006172 := h.w105203 w683356 w543430 w572249
  have w087342 : w124142 := h.w087342 w023574 w105203
  have w704564 : w356721 := h.w704564
  exact ⟨w087342, w704564⟩

end w439130.w705092.w494574.v383891

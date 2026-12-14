module
public import P.M93015
public import P.M85934
public import P.M70309
public import P.M84017

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial NumberField w351061 Height w439130.V.w618655 w439130.One
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def w247808 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : v963597 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (h : ℝ), card σ ≤ a → 𝓛.v074912 g → 𝓛.w588642 x V A → (w739731 g h fun i => x (.inl (𝓛.e i))) →
    ∃ (w172253 : v963597 σ r) (A' : _), w172253.v074912 (G g) ∧ w172253.w588642 x V A' ∧ w172253.s < 𝓛.s ∧ w172253.v319926 ≤ 𝓛.v319926 + G g * h ∧
      ∀ i f, 𝓛.ρ i = rename .inr f → w172253.ρ i = rename .inr f

def w334488 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : v963597 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  card σ + r ≤ a → 𝓛.v074912 g → 𝓛.w588642 x V A → 𝓛.s = 0 → ∑ l, logHeight₁ (x l) ≤ G g * 𝓛.v319926

def w134429 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ v992012 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → v732650 ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) ≤ ∑ l, logHeight₁ (x l) →
  w360535 x (Matrix.of v) ((∑ l, logHeight₁ (x l)) / k) → w536890 (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def w978806 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → ℚ) (v : σ → ι → ℚ)
  (x' : ι' → ℚ) (v' : σ → ι' → ℚ) (f : ι → ι') (a : InfinitePlace ℚ → σ → ι) (b : FinitePlace ℚ → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, w015344 x v (a w) ≠ 0) →
  (∀ w, w015344 x v (b w) ≠ 0) →
    w360535 x' (Matrix.of v') (w449595 (w015344 x v) (fun I s => x (I s)) a b - card σ ^ 2)

def w566677 : Prop := ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), 0 < g → (∀ i, v992012 g (ρ i)) → v732650 ρ x v →
  (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → ℚ) (v' : σ → _ → ℚ)
    (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ v992012 (2 * g) (ρ' i)) ∧ v732650 ρ' x' v' ∧
      (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def w958737 : Prop := ∀ g : ℕ, let Z := ((w522146 (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)
  2 ^ Z ^ (2 * g + 5) ≤ w719260 3 (10 ^ 15 * (g + 1) ^ 5)

def w301096 : Prop := v633830.v468098 → ∀ a G G', v155653 a G G' → w247808 a G'
def w681588 : Prop := ∀ a G G', v155653 a G G' → w805659.w210951 G → w737740 a G → w334488 a G'
def w448298 : Prop := ∀ a G, w976274 a G → (w842788 a G fun g => 2 ^ G g) → w203833 a G → w247808 a G →
  w334488 a G → w134429 a G
def w596160 : Prop := w564828.v786994.w416564 → w564828.v879065.w623690 → w978806
def w639399 : Prop := w575420 → v665907.w472291 → w426908 w332159 → w426908 w747220 → w978806 → w566677 →
  w958737 → (∀ a, w134429 a (w522146 a)^[9 ^ 9]) → w724852
def w325988 : Prop := w724852 → w983870

end w439130.V.v817492

import P.M58381
import P.M09459
import P.M27190

noncomputable section
namespace w439130.v819083
open MvPolynomial NumberField Module Height w439130.V w439130.V.v817492 w439130.V.w618655 w439130.w906888 w439130.w906888.w487073
open w439130.v274497 (w588642 v319926 w984033 w360535)
open w351061 (ht w719260)
open Fintype (card)

def w811703 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, v992012 (2 ^ 2 ^ g) (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), v732650 ρ x v →
      w536890 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, w015344 x v (a w) ≠ 0) → (∀ w, w015344 x v (b w) ≠ 0) →
        w449595 (w015344 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * v088870 (E g) F

def w864398 : Prop := w811703 fun g => w719260 3 (10 ^ 15 * (g + 1) ^ 5)

variable (a : ℕ) (G : ℕ → ℕ)

def w842788 (Y : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a →
  (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.v074912 g → w588642 𝓛 c₀ x V A → w536890 (Y g) (x ∘ .inl) ∨
    (w739731 (G g) (Y g * (v319926 c₀ + w697787 F)) fun i => x (.inl (𝓛.e i))) ∨
    w984033 𝓛 c₀ x A (G g) (Y g * (v319926 c₀ + w697787 F))

def w554606 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) ρ (c : γ → F) (h : ℝ) (y : Finset E)
  (z : Fin (card σ) → γ → E) q t₀ w741417, 𝒮.v052466 ρ (algebraMap F E ∘ c) n z q t₀ w741417 → finrank F E ≤ N → y.card ≤ N →
  (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → ∃ z' : Fin (card σ) → γ → F,
    (∀ b k, ht (z' b k) ≤ (N + 2) ^ 6 * (h + w697787 F)) ∧
    𝒮.v862333 (algebraMap F E ∘ c) t₀ w741417 (fun b k => algebraMap F E (z' b k)) ∧
    ∀ (t : Fin s → F) (ϑ : F), 𝒮.v703907 c t ϑ → ∀ b, 𝒮.w679957 ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.v015178 c t ϑ I ≠ 0 →
      (∀ j, 𝒮.w481404 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
        (∀ w : FinitePlace F, (∀ I', w (𝒮.v015178 c t ϑ I') ≤ w (𝒮.v015178 c t ϑ I)) →
          w (𝒮.w481404 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
        ∀ w : InfinitePlace F, (∀ I', w (𝒮.v015178 c t ϑ I') ≤ w (𝒮.v015178 c t ϑ I)) →
          w (𝒮.w481404 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp ((N + 2) ^ 6 * (h + w697787 F))

def w934016 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a →
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.v074912 g → w588642 𝓛 c₀ x V A →
  let t := fun i => x (.inl (𝓛.e i))
  w739731 (G g) (G g * v319926 c₀) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : w156643 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (ϑ : F),
    𝒮.v074912 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * v319926 c₀) ∧ 𝒮.v225906 ρ c 𝓛.e ∧ 𝒮.v703907 c t ϑ ∧ 𝒮.v724479 c t ϑ = x ∧
    w913216 (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin 𝓛.s → E) (w741417 : E) (h : ℝ),
      (∀ b k, ht (z b k) ≤ h) → 𝒮.v703907 (algebraMap F E ∘ c) t₀ w741417 →
      𝒮.v862333 (algebraMap F E ∘ c) t₀ w741417 (fun b k => algebraMap F E (z b k)) →
        w739731 (G g) (G g * (v319926 c₀ + |h|)) t ∨ 𝒮.v862333 c t ϑ z

def w247808 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (h : ℝ), card σ ≤ a → 𝓛.v074912 g → w588642 𝓛 c₀ x V A →
  (w739731 g h fun i => x (.inl (𝓛.e i))) → ∃ (w172253 : v963597 σ r) (c' : w172253.γ → F) (A' : _), w172253.v074912 (G g) ∧
    w588642 w172253 c' x V A' ∧ w172253.s < 𝓛.s ∧ v319926 c' ≤ v319926 c₀ + G g * h ∧ ∀ i f, 𝓛.ρ i = rename .inr f → w172253.ρ i = rename .inr f

def w334488 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, card σ + r ≤ a → 𝓛.v074912 g → w588642 𝓛 c₀ x V A → 𝓛.s = 0 →
  ∑ l, ht (x l) ≤ G g * v319926 c₀

def w343747 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), (∀ i, v992012 g (ρ i)) →
  (∀ l, x l ≠ 0) → v732650 ρ x v → ∃ (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.v074912 g ∧
    w588642 𝓛 c₀ x (Matrix.of v) A ∧ 𝓛.s = card σ ∧ v319926 c₀ = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def w389789 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r K k δ l y g Q : ℕ) (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (H η : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.v074912 g → w588642 𝓛 c₀ x V A → ∑ i, ht (x i) = H → w360535 x V (H / k) → w067547 (G (G g)) F ≤ η →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * (v319926 c₀ + η) ≤ H →
    w536890 (2 ^ G g) (x ∘ .inl) ∨ ∃ (w172253 : v963597 σ r) (c' : w172253.γ → F) (A' : Matrix (Fin w172253.s) (σ ⊕ Fin r) F),
      w172253.v074912 (G^[3] g) ∧ w588642 w172253 c' x V A' ∧ w172253.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → w172253.ρ i = rename .inr f) ∧
      v319926 c' ≤ v319926 c₀ + G^[3] g * max (2 ^ G g * (v319926 c₀ + η)) (H / ((Q : ℝ) + 1))

def w134429 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ v992012 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → v732650 ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) * (1 + w067547 (G^[3 * K + 3] g) F) ≤ ∑ l, ht (x l) →
  w360535 x (Matrix.of v) ((∑ l, ht (x l)) / k) → w536890 (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def w978806 : Prop := ∀ (F σ ι ι' : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → F)
  (v : σ → ι → F) (x' : ι' → F) (v' : σ → ι' → F) (f : ι → ι') (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, w015344 x v (a w) ≠ 0) →
  (∀ w, w015344 x v (b w) ≠ 0) →
    w360535 x' (Matrix.of v') (w449595 (w015344 x v) (fun I s => x (I s)) a b / finrank ℚ F - card σ ^ 2)

def w566677 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), 0 < g → (∀ i, v992012 g (ρ i)) →
  v732650 ρ x v → (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → F)
    (v' : σ → _ → F) (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ v992012 (2 * g) (ρ' i)) ∧
      v732650 ρ' x' v' ∧ (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def w891367 : Prop := w053831 → w554606
def w964330 : Prop := w214750.v126221.w030355 → ∀ a G G', v155653 a G G' → w332159 G →
  w737740 a G → v717933 a G → w481856 G → w925430 a G → w934016 a G'
def w623282 : Prop := w155274 → v734797.v518328 → v734797.w512530 → w554606 →
  ∀ a G G', v155653 a G G' → w934016 a G → w370811 a G → w610724 a G → w170519 a G →
  w842788 a G' fun g => 2 ^ G' g
def w301096 : Prop := v633830.v468098 → ∀ a G G', v155653 a G G' → w247808 a G'
def w681588 : Prop := ∀ a G G', v155653 a G G' → w805659.w210951 G → w737740 a G → w334488 a G'
def w051854 : Prop := w155274 → ∀ a G, w976274 a G → (w842788 a G fun g => 2 ^ G g) →
  v274497.w203833 a G → w247808 a G → w389789 a G
def w448298 : Prop := w155274 → w343747 → v262029.w988133.v633830.w054460 → ∀ a G, w976274 a G →
  w389789 a G → w334488 a G → w134429 a G
def w596160 : Prop := w564828.v879065.w623690 → w978806
def w295280 : Prop := w155274 → w575420 → v665907.w472291 → w426908 w332159 → w426908 w747220 → w978806 →
  w566677 → w958737 → (∀ a, w134429 a (w522146 a)^[9 ^ 9]) → w864398

end w439130.v819083

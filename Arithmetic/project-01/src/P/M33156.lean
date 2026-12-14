import P.M28860
import P.M49271
import P.M71333
import P.M16978

noncomputable section
namespace w439130.v819083
open MvPolynomial NumberField Module Height w439130.V w439130.V.v817492 w439130.V.w618655 w439130.V.w618655.w798481 w439130.w906888
open w439130.w906888.w487073
open w351061 (ht w719260)
open Fintype (card)

variable (E : ℕ → ℕ)

def w842224 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, v992012 (2 ^ 2 ^ g) (ρ i)) → (∀ k, v992012 g (p k) ∧ v992012 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      v732650 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      w536890 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, w015344 u v' (a w) ≠ 0) → (∀ w, w015344 u v' (b w) ≠ 0) →
        w449595 (w015344 u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * v088870 (E g) F

def w803156 : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  v992012 g Φ → ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
    aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ v992012 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + finrank ℚ F * v088870 (E g) F

def w090191 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : w351061.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), w260337 g P T → w360299 P T → card B ≤ g ^ 3 → (∀ β i, w913216 g P.x (u β i)) →
  (∀ β, P.w965591 (u β) ≠ 0) → ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F),
    w883391 (G g) P z → (w536890 (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * v088870 (E g) F

def w937335 : Prop := w155274 → ∀ E, w811703 E → w842224 fun g => E ((g + 1) ^ 3) + 1
def w328407 : Prop := w155274 → ∀ E G, Monotone G → w044721 G → w842224 E →
  w803156 fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def w038804 : Prop := w155274 → w575420 → w426908 w044721 → w937335 → w328407 →
  (w788424 fun g => 2 ^ (10 * (g + 2) ^ 3)) → w864398 →
  w451509.w134627 fun g => w719260 3 (10 ^ 26 * (g + 1) ^ 30)
def w218147 : Prop := ∀ E a G G', v155653 a G G' → w821595 G → w842224 E →
  w090191 (fun g => E (2 * (g + 1) ^ 4)) G'
def w402879 : Prop := w155274 → w575420 → w874488.w739761 → w874488.w919304 → w426908 w821595 →
  w426908 w606052 → w422351 → w312769 → w932927 → w218147 → w937335 → w864398 →
  w451509.w557829 fun g => w719260 3 (10 ^ 23 * (g + 1) ^ 60)
def w010373 : Prop := w155274 → w937335 → w864398 → w451509.w302033 fun g => w719260 3 (10 ^ 26 * (g + 1) ^ 30)

end w439130.v819083

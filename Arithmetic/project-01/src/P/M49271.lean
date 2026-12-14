import P.M70309
import P.M34581
import P.M02142
import P.M39165

noncomputable section
namespace w439130.w906888.w487073.w451509
open NumberField Height MvPolynomial Module w439130.V
open w351061 (ht)
open w439130.V.w618655 (w767388 w126701 Lift v383889 w855058 v992012 w536890 w854558 w913216 w440010 v732650 w015344
  w260337 w855163 v750023 w634614 w332159 w747220)
open w439130.V.w618655.Field (v686540 w133511)
open w439130.V.w618655.w798481 (w360299)
open w439130.V.v878938 (System)
open Fintype (card)

variable (G : ℕ → ℕ)

def w284779 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), v686540 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, w854558 g y (ξ β i)) → (∀ β, w693344 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, w133511 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : v294081 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → v088870 (G g₂) F ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          w739731 (G g₁) (r * J) fun i => z.val (X.T i)

def w395321 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), v686540 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (w107538 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, w854558 g y (ι (u a i))) → (∀ a, w693344 w107538 (u a) ≠ 0 ∧ w854558 g y (ι (w693344 w107538 (u a)))) →
    ∃ 𝒢 : Finset X.K, w133511 (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g ≤ g' → 1 ≤ g' * r → ∀ (z : v294081 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        v088870 (G g') F ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          w449595 (fun β => z.val (ι (w693344 w107538 (u β)))) (fun β i => z.val (ι (u β i))) a b →
          w739731 (G g) (r * J) fun i => z.val (X.T i)

def w349687 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : v750023 σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) → S.v074912 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), v732650 ρ x v → S.w588642 c (x ∘ .inl) → w618655.w899219 g x v →
        v088870 (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        w536890 (G g) (x ∘ .inl) ∨ w536890 (G g) (S.v456095 c (x ∘ .inl)) ∨
          w739731 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def v752461 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : v750023 σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) → S.v074912 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), v732650 ρ x v → S.w588642 c (x ∘ .inl) → w618655.w899219 g x v →
        v088870 (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        w536890 (G g) (x ∘ .inl) ∨ ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G g) ∧ S'.w588642 c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def w050735 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), v732650 ρ x v → w618655.w899219 g x v →
      v088870 (G g) F ≤ ∑ l, ht (x l) → w536890 (G g) (x ∘ .inl)

def w338281 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, v992012 g (ρ i)) → (∀ k, v992012 g (p k) ∧ v992012 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      v732650 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      w536890 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, w015344 u v' (a w) ≠ 0) → (∀ w, w015344 u v' (b w) ≠ 0) →
        w449595 (w015344 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          finrank ℚ F * v088870 (G g) F

def w998252 : Prop := ∀ (g : ℕ) (P : w351061.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), w260337 g P T → w360299 P T → card B ≤ g → (∀ β i, w913216 g P.x (u β i)) →
  (∀ β, P.w965591 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, w133511 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (w536890 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * v088870 (G g) F

def w557829 : Prop :=
  ∀ (g : ℕ) (P : w351061.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : w874488.v748001 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), w360299 P T → w260337 g P T → w855163 g 𝒞 →
    (∀ i, v992012 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y → w536890 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + v088870 (G g) F

def w335817 : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.w892719 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, w313156.v721114 S.β n (S.ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v → S.w192684 lead x → S.w536890 (G n) x ∨
      logHeight (S.w349835 v) ≤ S.rhs (1 / (n + 1)) 0 x + finrank ℚ F * v088870 (G n) F
end w439130.w906888.w487073.w451509

namespace w439130.w906888.w487073.w451509
open w439130.V
open w439130.V.w618655 (w767388 w126701 Lift v383889 w634614 w332159 w747220)

def w347205 (B : ℕ → ℕ) (k : ℕ) : ℕ := (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), B j
def w235124 (B : ℕ → ℕ) : ℕ → ℕ := w126701^[7] (w347205 B)

def w563477 : Prop := w249830 → ∀ B, w984917 B → w767388 (w347205 B) ∧ w984917 (w347205 B)
def w090488 : Prop := w155274 → ∀ G G', Lift G G' → w618655.v074912.v602443 G → w618655.Field.w065671 G →
  w731413 G → w284779 G'
def w572251 : Prop := w249830 → v665907.w639977 → ∀ G G', Lift G G' → w618655.v074912.v602443 G →
  w618655.Field.w632519 G → w618655.Field.w364625 G → w284779 G → w395321 G'
def w247632 : Prop := w249830 → w618655.Field.w116457 → ∀ G G', Lift G G' → w618655.v074912.v602443 G → w747220 G →
  w618655.Field.w115746 G → w618655.Field.w659887 G → w395321 G → w349687 G'
def w631128 : Prop := w249830 → ∀ G G', v383889 1 G G' → w634614 G → w349687 G → v752461 G'
def w214198 : Prop := w249830 → ∀ G G', v383889 1 G G' → v752461 G → w050735 G'
def w315431 : Prop := w249830 → v665907.w472291 → ∀ G G', Lift G G' → w332159 G → w747220 G →
  w050735 G → w811703 G'
def w703689 : Prop := w249830 → ∀ G G', Lift G G' → w332159 G → w811703 G → w338281 G'
def w065694 : Prop := w249830 → v878938.w449102 → ∀ G G', Lift G G' → w338281 G →
  w618655.w798481.w044721 G → w618655.w798481.w768123 G → w335817 G'
def w787850 : Prop := w249830 → ∀ G G', Lift G G' → w335817 G → w299671 G'
def w039142 : Prop := w249830 → ∀ G G', Lift G G' → w338281 G → w302033 G'
def w803928 : Prop := w249830 → ∀ G G', Lift G G' → w618655.w798481.w788424 G → w299671 G →
  w134627 G'
def w724341 : Prop := w249830 → ∀ G G', Lift G G' → w618655.v074912.v602443 G → w618655.Field.w632519 G →
  w811703 G → w998252 G'
def w057562 : Prop := w249830 → w874488.w739761 → w874488.w919304 → ∀ G G', Lift G G' →
  w618655.v074912.v602443 G → w618655.Field.w659887 G → w618655.w798481.w626318 G → w998252 G → w557829 G'
def w851057 : Prop := w866641 → w850248.w469660 → ∀ G, w557829 G → w368785 G
def w484088 : Prop := w618655.w011933 → ∀ B, Computable B → Computable (w235124 B)
def w636862 : Prop := ∀ G, w368785 G → w984376

end w439130.w906888.w487073.w451509

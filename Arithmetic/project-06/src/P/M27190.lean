import P.M43986
import P.M40798

noncomputable section
namespace w439130.v274497
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.One v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.w214750.v126221 (subst)
open w439130.V.v621234 (w884527)
open w439130.w966260.Core (v827334)
open w351061 (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def w868657 {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def w360535 {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F) (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ), (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F, C.det ≠ 0 →
      (∀ w, (∀ a, w868657 w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def v319926 {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : v963597 σ r) (c : 𝓛.γ → F)

def w718181 (x v : σ ⊕ Fin r → F) : Prop := ∀ i, ∑ l, w021680 c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure w588642 (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, w021680 c x (𝓛.ρ i) = 0
  w746881 : aeval x (v882934 fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : w991101 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, w718181 𝓛 c x (V i)
  w108307 : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  w717806 : ∀ k, w718181 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, w021680 c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def v354052 {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def v645707 {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, w718181 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ w168457 m ≤ Λ ∧ (∀ w : FinitePlace F, v354052 x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, v354052 x A ν fun t => w t ≤ Real.exp Λ

def w984033 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, w913216 g (Sum.elim c' x) (ν b l)) ∧ v645707 𝓛 c x A ν Λ

def w426520 {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F) (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : w636955 ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def v687809 (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def w434779 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : v963597 σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → w588642 𝓛 c x V A → v645707 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (w697787 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J → w360535 x V (J / k) →
  let z := w426520 ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (w568087 : InfinitePlace F → w289150 σ s 𝓛.s r) (κ₁ : FinitePlace F → w289150 σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range w568087 ∪ Set.range κ₁, κ.v703907 z W) ∧
    (∀ (w : InfinitePlace F) i, w (v687809 u (w568087 w).real ((w568087 w).v493246 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (v687809 u (κ₁ w).real ((κ₁ w).v493246 z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ w136331 (fun κ : w289150 σ s 𝓛.s r => v687809 u κ.real (κ.w464261 z D W l')) w568087 κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def w435798 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.v074912 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → w588642 𝓛 c₀ x V A →
  v645707 𝓛 c₀ x A ν Λ → (∀ b l, w913216 g (Sum.elim c' x) (ν b l)) →
  (w739731 (G g) (G g * (v319926 c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : v827334 γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), v225906 (G g) 𝓜 I ∧ 𝒩.classes.v074912 (G g) ∧
    w094771 I c ∧ (∀ k, ht (c k) ≤ G g * (v319926 c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), w094771 I c'' → w884527 𝓜 c'' T Θ v' →
      𝒩.w323743 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    w884527 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, ht (v f) ≤ G g * (v319926 c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = w426520 ε x V A ν ∧
    ∀ κ : w289150 σ s 𝓛.s r, κ.v703907 (w426520 ε x V A ν) W → κ ∈ Set.range 𝒩.w667821

def w203833 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : v963597 σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.v074912 g → w588642 𝓛 c x V A → w984033 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (v319926 c + Λ + w067547 (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J → w360535 x V (J / k) →
    w739731 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def w885023 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s → 𝓛.v074912 (2 ^ 2 ^ L) →
  w588642 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ w289288 K k L : ℕ) * (v319926 c + w067547 (2 ^ 2 ^ w289288 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → w360535 x V (J / k) → w739731 (2 ^ 2 ^ w289288 K k L) (J / (Q + 1)) (x ∘ .inl)

def w242641 : Prop := w970938 → w287398 → w434779
def w055664 : Prop := w450958 → w575420 → ∀ a G G', v817492.v155653 a G G' → w878190 a G → w435798 a G'
def w550665 : Prop := w155274 → w575420 → w434779 → w750940 → ∀ a G G', v817492.v155653 a G G' →
  w435798 a G → w517102 a G → w203833 a G'
def w455043 : Prop := w155274 → w575420 → (∀ a, w203833 a (v538031 a 8)) → w885023

end w439130.v274497

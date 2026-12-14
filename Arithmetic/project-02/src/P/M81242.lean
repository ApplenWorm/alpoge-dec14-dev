module
public import P.M95733
public import P.M61112
public import P.M77983

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial Matrix Height w439130.V.w618655 w439130.V.w564828
open w439130.w966260.w930355 (v721114)
open w439130.V.w214750 (v547350)
open w439130.V.w214750.v126221 (subst w030355 w738751)
open Fintype (card)

def size (L : ℕ) : ℕ := 2 ^ 2 ^ L

def w353121 (a k : ℕ) : ℕ := (1000 * (a + 1)) ^ k

def v686540 (X L : ℕ) {σ K : Type} [CommRing K] (y : σ → K) (f : K) : Prop :=
  ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ v721114 X (size L) P ∧ aeval (fun o : Option σ => o.elim f y) P = 0

structure Germ (F : Type) [Field F] : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis ℚ T
  D : Fin s → Derivation ℚ K K
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
  z : v294081 K F
  isLocal : v547350 z
  w348245 : Subfield.closure (z.A : Set K) = ⊤
  mem : ∀ i, T i ∈ z.A

attribute [instance] Germ.field Germ.charZero

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def w799124 (X L : ℕ) (f : 𝒢.K) : Prop := f ∈ 𝒢.z.A ∧ v686540 X L 𝒢.T f

def v810589 (X L : ℕ) {κ : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  LinearIndependent 𝒢.K v ∧ ∀ a i, 𝒢.w799124 X L (v a (𝒢.T i))

def v185676 (X L : ℕ) {κ β : Type} [Fintype κ] [Fintype β] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop := 𝒢.v810589 X L (Sum.elim v u) ∧ card κ + card β = 𝒢.s

def w581994 {κ ι : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) : Matrix κ ι F :=
  Matrix.of fun a l => 𝒢.z.val (v a (f l))

def w131981 (a X L k : ℕ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 2 ≤ X ∧
  ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → v721114 X (size (L + w353121 a k)) H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def w262278 (a X L L' : ℕ) (J : ℝ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 0 < L ∧ 2 ≤ X ∧
  ∃ m : ℕ, ((m + 2) ^ size L' : ℕ) * Real.log X ≤ J ∧
    ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → w439130.v665907 (size L') m J H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def v502187 (a X L : ℕ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  card ι ≤ a ∧ ∀ l, 𝒢.w799124 X L (f l) ∧ 𝒢.z.val (f l) ≠ 0

def v752461 (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  𝒢.v502187 a X L f ∧ ∑ l, logHeight₁ (𝒢.z.val (f l)) ≤ a * J

structure v938478 {F' : Type} [Field F'] [Algebra F F'] (𝒢' : Germ F') where
  j : 𝒢.K →+* 𝒢'.K
  e : Fin 𝒢.s ↪ Fin 𝒢'.s
  coord : ∀ i, 𝒢'.T (e i) = j (𝒢.T i)
  val : ∀ x ∈ 𝒢.z.A, j x ∈ 𝒢'.z.A ∧ 𝒢'.z.val (j x) = algebraMap F F' (𝒢.z.val x)
  deriv : ∀ x, (∀ i, 𝒢'.D (e i) (j x) = j (𝒢.D i x)) ∧ ∀ k ∉ Set.range e, 𝒢'.D k (j x) = 0
end Germ

def w904424 : Prop := ∀ (a X L : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (h : MvPolynomial ι ℤ) (x : ι → K), card ι ≤ 2 ^ (a + 2) → a ≤ L → 2 ≤ X →
  (∀ i, v721114 X (size L) (ρ i)) → v721114 X (size L) h → w991101 T ρ x →
    v686540 X (L + 900 * (a + 1)) (fun t : T => x t) (aeval x h)

def w395949 : Prop := ∀ (a X L s : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Fin s → K) (y : ι → K),
  IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, v686540 X L T (y l)) →
    (∀ P, v721114 X (size L) P → v686540 X (L + w353121 a 1) T (aeval y P)) ∧ ∀ f, v686540 X L T f → AlgebraicIndependent ℚ y →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f → v686540 X (L + w353121 a 1) y f

def w215011 : Prop := ∀ (a X L s : ℕ) (K μ : Type) [Field K] [CharZero K] [Fintype μ] (T : Fin s → K) (y : μ → K)
  (b : K), IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, v686540 X L T (y m)) → v686540 X L T b →
  IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → ∃ (P : Polynomial (MvPolynomial μ ℤ)) (N : ℕ), 0 < N ∧
    P.leadingCoeff = C (N : ℤ) ∧ w966260.w930355.w901085 X (size (L + w353121 a 3)) P ∧ P.eval₂ (aeval y).toRingHom b = 0

def w311652 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.w799124 X L f → 𝒢.w799124 X' L' f) ∧ (2 ≤ X → 𝒢.v810589 X L 𝒢.D ∧ ∀ i, 𝒢.w799124 X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a →
    (∀ l, 𝒢.w799124 X L (y l)) → v721114 X (size L) P → 𝒢.w799124 X (L + w353121 a 1) (aeval y P)) ∧
  (∀ f, 𝒢.w131981 a X L 0 → 𝒢.w799124 X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.w799124 X (L + 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.w131981 a X L 2 → 𝒢.w799124 X L f → (∀ i, 𝒢.w799124 X L (v (𝒢.T i))) →
    𝒢.w799124 X (L + w353121 a 2) (v f)) ∧
  ∀ L' J, 𝒢.w262278 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧ ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ →
    (L₁' ≤ L' → 𝒢.w262278 a₁ X L₁ L₁' J) ∧ (∀ k, L₁ + w353121 a₁ k ≤ L' → 𝒢.w131981 a₁ X L₁ k) ∧
    ∀ k, L₁ + w353121 a₁ k < L' → 𝒢.w131981 a₁ (X ^ 2 ^ size L₁) L₁ k

def w573378 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ), 𝒢.w131981 a X L 2 →
  (∀ (μ ν : Type) [Fintype μ] [Fintype ν] (M : Matrix μ ν 𝒢.K), card ν ≤ a → (∀ i j, 𝒢.w799124 X L (M i j)) →
    (M.map 𝒢.z.val).rank = M.rank) ∧
  (∀ (μ : Type) [Fintype μ] [DecidableEq μ] (M : Matrix μ μ 𝒢.K), card μ ≤ a → (∀ i j, 𝒢.w799124 X L (M i j)) →
    𝒢.w799124 X (L + w353121 a 2) M.det ∧ (∀ i j, 𝒢.w799124 X (L + w353121 a 2) (M⁻¹ i j)) ∧ M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹) ∧
  ∀ (κ : Type) [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.v810589 X L v → card κ ≤ 𝒢.s ∧
    (∀ c : κ → 𝒢.K, (∀ i, 𝒢.w799124 X L ((∑ b, c b • v b) (𝒢.T i))) → ∀ b, 𝒢.w799124 X (L + w353121 a 2) (c b)) ∧
    ∀ (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K), (∀ m i, 𝒢.w799124 X L (A m i)) → (∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.v810589 X (L + w353121 a 2) (Sum.elim v u) ∧ ∀ d : Derivation ℚ 𝒢.K 𝒢.K,
        d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔ ∀ m, ∑ i, A m i * d (𝒢.T i) = 0

def w017817 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (t : κ → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.w131981 a X L 3 → 𝒢.v502187 a X L t → 𝒢.v810589 X L v →
  w693344 v t ≠ 0 → ∃ P : Matrix κ κ 𝒢.K, let v' := fun i => ∑ b, P i b • v b
    (∀ i b, 𝒢.w799124 X (L + w353121 a 3) (P i b)) ∧ P.map 𝒢.z.val = (w544777 (𝒢.z.val ∘ t) (𝒢.w581994 v t) id)⁻¹ ∧
    (w544777 (𝒢.z.val ∘ t) (𝒢.w581994 v t) id).det ≠ 0 ∧ 𝒢.v810589 X (L + w353121 a 3) v' ∧
    (∀ i k, v' i (t k) = if i = k then t k else 0) ∧
    (v116952 (Submodule.span 𝒢.K (Set.range v)) → ∀ i k, ⁅v' i, v' k⁆ = 0)

def v834387 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (β : Type) [Fintype β] (y : β → 𝒢.K),
  (AlgebraicIndependent ℚ y ↔ LinearIndependent 𝒢.K fun b i => 𝒢.D i (y b)) ∧ ∀ (a X L : ℕ) (f : 𝒢.K),
    𝒢.w131981 a X L 2 → AlgebraicIndependent ℚ y → (∀ b, 𝒢.w799124 X L (y b)) → 𝒢.w799124 X L f →
    (∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0) → ∃ P : MvPolynomial (Option β) ℤ,
      v721114 X (size (L + w353121 a 2)) P ∧ aeval (fun o : Option β => o.elim f y) P = 0 ∧
        aeval (fun o : Option β => 𝒢.z.val (o.elim f y)) (pderiv none P) ≠ 0

def w836953 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L d : ℕ) (μ : Type) [Fintype μ]
  (y : μ → 𝒢.K) (b : 𝒢.K) (w : AbsoluteValue F ℝ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, 𝒢.w799124 X L (y m)) →
  𝒢.w799124 X L b → IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → (∀ n : ℕ, n ≠ 0 → 1 ≤ w n * n ^ d) →
  (∀ m, w (𝒢.z.val (y m)) ≤ 1) → w (𝒢.z.val b) ≤ X ^ ((d + 1) * size (L + w353121 a 4))

def w768274 : Prop := ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (a X L : ℕ)
  (π τ : Type) [Fintype π] [Fintype τ] (p : π → 𝒢.K) (U : Finset τ) (ρ : τ → MvPolynomial (π ⊕ τ) ℤ) (ω : τ → F),
  𝒢.s ≤ a → a ≤ L → 2 ≤ X → card π + card τ ≤ 2 ^ a → (∀ k, 𝒢.w799124 X L (p k)) → (∀ i, v721114 X (size L) (ρ i)) →
  w991101 U (fun i => subst (fun k => algebraMap F₀ F (𝒢.z.val (p k))) (ρ i)) ω →
    ∃ (𝒢' : Germ F) (ε : 𝒢.v938478 𝒢') (c : τ → 𝒢'.K) (e : Fin 𝒢.s ⊕ U ≃ Fin 𝒢'.s),
      (∀ i, 𝒢'.w799124 X (L + w353121 a 1) (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧ (∀ i, e (.inl i) = ε.e i) ∧
      (∀ i, 𝒢'.T (e (.inr i)) = c i) ∧ ∀ i ∉ U, aeval (Sum.elim (ε.j ∘ p) c) (ρ i) = 0

def v258121 : Prop := ∀ (𝒢 : Germ ℚ) (a X L A : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), 𝒢.s + card τ ≤ a →
  w353121 a 3 ≤ A → 𝒢.w262278 a X L (A ^ (2 * card τ + 2) * L) J →
    ∃ (𝒢' : Germ ℚ) (ε : 𝒢.v938478 𝒢') (c : τ → 𝒢'.K) (X' L' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' ≤ A ^ (2 * card τ + 1) * L ∧
      𝒢'.s ≤ 𝒢.s + card τ ∧ (∀ i, 𝒢'.w799124 X' L' (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧
      (∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) ∧ 𝒢'.w262278 a X' L' (A * L') J

def w716025 : Prop := (∀ (F₀ F : Type) [Field F₀] [Field F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
    (ε : 𝒢.v938478 𝒢') (X L : ℕ) f, 𝒢.w799124 X L f → 𝒢'.w799124 X L (ε.j f)) ∧
  ∃ 𝒢 : Germ ℚ, 𝒢.s = 0 ∧ ∀ a L L' (J : ℝ), a ≤ L → 0 < L → (2 ^ size L' : ℕ) ≤ J → 𝒢.w262278 a 2 L L' J

def v477383 : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < a → 𝒢.w262278 a X L (w353121 a 9 * L) J →
  𝒢.v752461 a X L J f → 𝒢.v185676 X L v u → (∀ i l, v i (f l) = 0) → LinearIndependent ℚ (𝒢.w581994 u f).row →
    ¬ w950587 (𝒢.z.val ∘ f) (w217348 ι) (𝒢.w581994 u f) (J / a)

def w712465 : Prop := v817492.w575420 → (∀ a, v817492.w737740 a (v817492.w522146 a)^[81]) → w904424
def w356709 : Prop := w866641 → w850248.w469660 → w904424 → w395949
def w862270 : Prop := w850248.w469660 → w395949 → w311652
def w917769 : Prop := w311652 → w573378
def w277993 : Prop := w311652 → w573378 → w017817
def w856814 : Prop := w866641 → w395949 → w311652 → v834387
def w049374 : Prop := v817492.w575420 → (∀ a, v817492.w925430 a (v817492.w522146 a)^[81]) → w395949 →
  w215011
def w125875 : Prop := w215011 → w836953
def w833434 : Prop := w030355 → w866641 → w850248.w469660 → w904424 → w768274
def w157621 : Prop := w738751 → w311652 → w768274 → v258121
def w144575 : Prop := One.w885023 → w702182 → w311652 → w573378 → v834387 → v477383

end w439130.V.w121505

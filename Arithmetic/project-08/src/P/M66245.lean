module
public import P.M51912
public import P.M77135
public import P.M41776
public import P.M77983

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField Height MvPolynomial Module w439130.V.w972680
open w439130.w966260.Core (v827334)
open Fintype (card)

structure v686540 (g : ℕ) (X : v386368) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, w854558 g y (c j)) ∧ (∀ l, w854558 g y (w l)) ∧ ∀ i, w854558 g y (X.T i)

def w133511 (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, w854558 g y x

variable (G : ℕ → ℕ)

def w728494 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), w991101 T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ w440010 w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def w955944 : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), w440010 w x → (∀ i ∉ T, aeval w (ρ i) = 0) → w991101 T ρ x → w991101 T ρ w

def w115746 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] [CharZero F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : v750023 σ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) → S.v074912 g → v732650 ρ x v → S.w588642 c (x ∘ .inl) →
    ∃ (X : v386368) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      v686540 (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' ∧ w440010 (Sum.elim c' x') (Sum.elim c x) ∧
      ∀ i, aeval x' (ρ i) = 0

def w116457 : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ w107538 : Basis σ K (Derivation ℚ K K), v732650 ρ x fun s l => w107538 s (x l)

def w659887 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K), E.w889322 g w →
  gen w = ⊤ → w133511 g E.y 𝒢 → ∃ h : MvPolynomial ι ℤ, v992012 (G g) h ∧ aeval w h ≠ 0 ∧
    ∀ (F : Type) [Field F] (w' : ι → F), w440010 w w' → aeval w' h ≠ 0 →
      ∃ z : v294081 E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def w632519 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
  E.w889322 g w → w133511 g E.y S → (∀ f ∈ S, f ∈ gen w) → ∃ 𝒢 : Finset E.K, w133511 (G g) E.y 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def w617428 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K)
  (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K), v686540 g X y c w → (∀ j, w854558 g y (D (c j))) →
  (∀ i, w854558 g y (D (X.T i))) → ∀ x, w854558 g y x → w854558 (G g) y (D x)

def w352047 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), v686540 g X y c w →
    ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), w854558 (G g) y ϑ ∧ w596923 (G g) W ∧ W.Monic ∧
      w930919 c X.T ϑ W = 0 ∧ w930919 c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧ v896987 c X.T ϑ W ∧
      ∀ g' ≥ g, ∀ x : X.K, w854558 g' y x → ∃ q a, v992012 (G g') q ∧ w596923 (G g') a ∧ w021680 c X.T q ≠ 0 ∧
        w021680 c X.T q * x = w930919 c X.T ϑ a

def w640298 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), v686540 g X y c w → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    (∀ i, w854558 g y (η i) ∧ w854558 g y (η' i)) → w693344 X.D η ≠ 0 → w693344 X.D η' ≠ 0 →
    (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, v992012 (G g) P ∧
      w021680 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      w693344 X.D η' * η' i₀ * w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(w693344 X.D η * η i₀ * w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def w414302 : Prop := ∀ (X : v386368), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, w693344 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), card B' ≤ 1 + (X.s + 1) * card B ∧
      (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧ η root = X.T ∧ w693344 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, w693344 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def w065671 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), v686540 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, w854558 g y (ξ β i)) → (∀ β, w693344 X.D (ξ β) ≠ 0) →
    ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : v827334 γ X.s Φ B') (ϑ : X.K) (v : Φ → X.K),
      w674945 (G g) 𝓜 ∧ w854558 (G g) y ϑ ∧ (∀ f, w854558 (G g) y (v f)) ∧
      w072041 𝓜 (v064536 c) ∧ w233324 𝓜 (v064536 c) ∧
      w021680 c X.T 𝓜.dl ≠ 0 ∧ w930919 c X.T ϑ 𝓜.W = 0 ∧
      (∀ f, w021680 c X.T 𝓜.dl * v f = w930919 c X.T ϑ (𝓜.el f)) ∧
      (∀ β', v (𝓜.w353116 β') * w693344 X.D (v ∘ 𝓜.fr β') = 1) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def w284779 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), v686540 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, w854558 g y (ξ β i)) → (∀ β, w693344 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, w133511 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : v294081 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          w739731 (G g₁) (r * J) fun i => z.val (X.T i)

def w271638 : Prop := ∀ (X : v386368) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = gen c →
  ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
  (w107538 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
  ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n) (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
    IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧ (∀ a, w850248.v901424 X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
      ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
    ∀ u : Fin n → K₀, w850248.w965591 (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (w850248.w965591 w107538 u)

def w921464 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
  (ρ : E.K), E.w889322 g c → E.w889322 g y → w854558 g E.y ρ → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ →
  ∃ S : Finset E.K, w133511 (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F] (z : v294081 E.K F),
    (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ →
    (∀ a ∈ S, w (z.val a) ≤ μ) → (∀ i, w (z.val (y i)) ≤ 1) →
      w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def w364625 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), v686540 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (w107538 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, w854558 g y (ι (u a i))) → (∀ a, w693344 w107538 (u a) ≠ 0 ∧ w854558 g y (ι (w693344 w107538 (u a)))) →
    ∃ (ψ : X.K) (S 𝒢 : Finset X.K), w133511 (G g) y 𝒢 ∧ (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
      ∀ (F : Type) [Field F] (z : v294081 X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (w693344 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (w693344 w107538 (u a)))) ≤ G g * m * w (z.val (w693344 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (w693344 w107538 (u a)))) ≤ m * w (z.val (w693344 X.D (ι ∘ u a ∘ e))))

def w395321 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), v686540 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (w107538 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, w854558 g y (ι (u a i))) → (∀ a, w693344 w107538 (u a) ≠ 0 ∧ w854558 g y (ι (w693344 w107538 (u a)))) →
    ∃ 𝒢 : Finset X.K, w133511 (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g + finrank ℚ F ≤ g' → 1 ≤ g' * r → ∀ (z : v294081 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          w449595 (fun β => z.val (ι (w693344 w107538 (u β)))) (fun β i => z.val (ι (u β i))) a b →
          w739731 (G g) (r * J) fun i => z.val (X.T i)

def w966245 : Prop := w866641 → w728494 → w955944 → ∀ G G', Lift G G' → v074912.v602443 G →
  w115746 G'
def w826350 : Prop := w866641 → w850248.w469660 → w116457
def w975875 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w659887 G'
def w907043 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w332159 G → w632519 G'
def w387619 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w617428 G'
def w050876 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w352047 G'
def w701165 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w640298 G'
def w355578 : Prop := w573061 → w414302
def w128635 : Prop := w556898 → w123252 → w427214 → w414302 →
  ∀ G G', Lift G G' → v074912.v602443 G → w617428 G → w352047 G → w640298 G → w065671 G'
def w090488 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w065671 G → w731413 G → w284779 G'
def w095271 : Prop := w850248.w248227 → w850248.w469660 → w271638
def w734786 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w921464 G'
def w003817 : Prop := w271638 → w850248.w044463 → w850248.w608567 → w850248.w469660 →
  ∀ G G', Lift G G' → v074912.v602443 G → w617428 G → w921464 G → w364625 G'
def w572251 : Prop := v665907.w639977 → ∀ G G', Lift G G' → v074912.v602443 G → w632519 G →
  w364625 G → w284779 G → w395321 G'
def w247632 : Prop := w116457 → ∀ G G', Lift G G' → v074912.v602443 G → w747220 G → w115746 G →
  w659887 G → w395321 G → w349687 G'

end w439130.V.w618655.Field

module
public import P.M38282
public import P.M41776

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w351061 Finset

structure Base (σ : Type) : Type 1 where
  k : Type
  [field : Field k]
  [charZero : CharZero k]
  b : σ → k
  adjoin_eq : adjoin ℚ (Set.range b) = ⊤

attribute [instance] Base.field Base.charZero

section Defs
variable {k F : Type} [Field k] [Field F]

def w451606 (z : v294081 k F) (Γ : Finset k) : Prop := (∀ g ∈ Γ, g ∈ z.A) ∧ ∀ q : ℚ, (q : k) ∈ z.A

def w972464 (z : v294081 k F) (B : k[X]) : F[X] := ∑ j ∈ B.support, monomial j (z.val (B.coeff j))

def spec (z : v294081 k F) (G : k[X][X]) : F[X][X] := ∑ i ∈ G.support, monomial i (w972464 z (G.coeff i))

def Over {L : Type} [Field L] [Algebra k L] (z : v294081 L F) (z₀ : v294081 k F) : Prop :=
  ∀ c ∈ z₀.A, algebraMap k L c ∈ z.A ∧ z.val (algebraMap k L c) = z₀.val c

def v405209 (G G' : k[X][X]) : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y t' y' : K),
  w887255 G t y ∧ w887255 G' t' y'

def w326854 (w : AbsoluteValue F ℝ) (N : ℕ) (x : F) (B : ℝ) : Prop := w x ≤ N * B ∧ (IsNonarchimedean w → w x ≤ B)

def w556843 [NumberField F] (a : InfinitePlace F → F) (b : FinitePlace F → F) : ℝ :=
  (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b w))) / finrank ℚ F

def v721114 {L M : Type} [Field L] [Algebra k L] [Fintype M] [NumberField F] (D : M → Derivation k L L) (z : v294081 L F)
    (S : Finset L) (Ξ : M → Finset L) (E : ℝ) : Prop :=
  ∀ (a : M → InfinitePlace F → L) (b : M → FinitePlace F → L), (∀ i v, a i v ∈ Ξ i) → (∀ i w, b i w ∈ Ξ i) →
    (∀ w : FinitePlace F, (∀ c ∈ S, w (z.val c) = 1) → ∀ i, w (z.val (b i w)) = 1) →
      ∑ i, w556843 (fun v => z.val (D i (a i v) / a i v)) (fun w => z.val (D i (b i w) / b i w)) ≤ E

def w971137 {L M : Type} [Field L] [Algebra k L] (D : M → Derivation k L L) (Ξ : M → Finset L) : Prop :=
  ∃ r : M → ℕ, Function.Injective r ∧ ∀ i, ∀ u ∈ Ξ i, D i u ≠ 0 ∧ ∀ j, r i < r j → D j u = 0

variable {K : Type} [Field K] [Algebra k K] {𝓑 : v354052 k K} {M : Type} [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M)

def w006719 (a b : 𝓑.v185394) : P.L := (Matrix.of fun b' c => v821038 P (.inr (j c)) b')⁻¹ a b

def w495069 (a : 𝓑.v185394) (i : M) : P.L := ∑ b, w006719 P j a b * v821038 P (.inr i) b

def v455516 (o : M) (a₀ a : 𝓑.v185394) (i : M) : P.L :=
  w495069 P j a i / w495069 P j a o / (w495069 P j a₀ i / w495069 P j a₀ o)

def v739766 (o : M) (a₀ a₁ : 𝓑.v185394) (i : M) : P.L := P.pd (.inr i) (v455516 P j o a₀ a₁ i) / w495069 P j a₀ i
end Defs

def v234420 : Prop := ∀ (σ : Type) [Finite σ] (Γ : (X : Base σ) → Finset X.k), ∃ (n : ℕ) (X : Fin n → Base σ),
  ∀ (F : Type) [Field F] [CharZero F] (b : σ → F), ∃ (i : Fin n) (z : v294081 (X i).k F), w451606 z (Γ (X i)) ∧
    ∀ s, (X i).b s ∈ z.A ∧ z.val ((X i).b s) = b s

def v155653 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), w887255 G t y → ∀ Γ : Finset K, ∃ (Γ₀ : Finset k) (B : k[X]), B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : v294081 k F), w451606 z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (w972464 z₀ B).eval t' ≠ 0 → ∃ z : v294081 K F, w451606 z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y' ∧ ∀ D' : Derivation ℤ F F, D t = 1 → (∀ c, D' (z₀.val c) = 0) →
          ∀ g ∈ Γ, D' (z.val g) = z.val (D g) * D' t'

def w480386 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), w887255 G t y → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : v499093 D ι)
    (Γ : Finset P.L), ∃ (Γ₀ : Finset k) (N : ℕ), ∀ (F : Type) [Field F] (z₀ : v294081 k F), w451606 z₀ Γ₀ →
      ∀ T : Set (F × F), (∀ p ∈ T, (spec z₀ G).evalEval p.1 p.2 = 0) → N < (Prod.fst '' T).encard →
        ∃ z : v294081 P.L F, w451606 z Γ ∧ Over z z₀ ∧ ∀ i, (z.val (P.x i t), z.val (P.x i y)) ∈ T

def w771593 : Prop := ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]),
  (∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), w030724 k K ∧ w887255 G t y) ∨
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : v294081 k F), w451606 z Γ →
      ∀ (K : Type) [Field K] [Algebra F K] (t y : K), w030724 F K → ¬ w887255 (spec z G) t y

def w726977 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  w030724 k K → w887255 G t y → ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : v294081 k F), w451606 z Γ →
    ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), w887255 (spec z G) t' y' → w236986 F K' = w236986 k K

def v231799 : Prop := ∀ (k : Type) [Field k] [CharZero k] (G G' : k[X][X]), v405209 G G' → ∃ Γ : Finset k,
  ∀ (F : Type) [Field F] (z : v294081 k F), w451606 z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K),
    w887255 (spec z G) t y → ∃ t' y' : K, w887255 (spec z G') t' y'

def w049730 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (f : K),
  IsAlgebraic (adjoin ℚ (Set.range y)) f → ∃ (Γ : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K F), w451606 z Γ → ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def w293232 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K) (n : ℕ),
  w887255 G t y → G.IsPrimitive → w027929 G n → ∀ (k₀ : Subfield k) (p : Fin (2 * n ^ 2 + 1) → k × k),
    Function.Injective (Prod.fst ∘ p) → (∀ i, (p i).1 ∈ k₀ ∧ (p i).2 ∈ k₀ ∧ G.evalEval (p i).1 (p i).2 = 0) →
      ∃ c : k, c ≠ 0 ∧ ∀ i j, c * (G.coeff i).coeff j ∈ k₀

def w441203 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), w030724 k K → w887255 G t y → w027929 G n →
    (v566686 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (v566686 k K).encard + c) ∧ w236986 k K ≤ c

def w016441 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  2 ≤ w236986 k K → ∃ (G : k[X][X]) (t y : K), w887255 G t y ∧ w027929 G (n (w236986 k K))

def v298554 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ), ∃ T : Finset X.k, 0 ∉ T ∧
  ∀ (K : Type) [Field K] [Algebra X.k K] (G : X.k[X][X]) (t y : K) (D : Derivation X.k K K), w887255 G t y → D t = 1 →
    ∀ (A M : Type) [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M] (P : v499093 D (A ⊕ M)) (S : Finset P.L)
      (Ξ : M → Finset P.L), 0 ∉ S → (∀ c ∈ T, algebraMap X.k P.L c ∈ S) → (∀ a, P.x (.inl a) t ∈ S) →
      w971137 (P.pd ∘ Sum.inr) Ξ → ∀ ε > (0 : ℝ), ∃ Γ : Finset P.L, ∀ d ∈ 𝒟, ∃ C : ℝ,
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : v294081 P.L F) (H : ℝ), w451606 z Γ → 0 ≤ H →
          (∀ s, ht (z.val (algebraMap X.k P.L (X.b s))) ≤ H) → (∀ i, ht (z.val (P.x i t)) + ht (z.val (P.x i y)) ≤ H) →
            v721114 (P.pd ∘ Sum.inr) z S Ξ (2 * ∑ c ∈ S, ht (z.val c) + ε * H + err C (Real.log |(discr F : ℝ)|) / d)

def v741303 : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ) (K : Type) [Field K] [Algebra X.k K]
  (𝓑 : v354052 X.k K) (y : K), w030724 X.k K → 2 ≤ w236986 X.k K →
    ∃ (Ξ Γ : Finset K) (S : Finset X.k) (C : ℝ), (∀ u ∈ Ξ, 𝓑.D u ≠ 0) ∧ 0 ∉ S ∧ 0 ≤ C ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K F) (E : ℝ) (S' : Finset K), w451606 z Γ → 0 ≤ E →
        (∀ c ∈ S, algebraMap X.k K c ∈ S') → v721114 (fun _ : Unit => 𝓑.D) z S' (fun _ => Ξ) E →
          ht (z.val 𝓑.t) + ht (z.val y) ≤ C * (1 + ∑ s, ht (z.val (algebraMap X.k K (X.b s))) + E)

def w398081 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ (𝓑 : v354052 k K) (M : Type) [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M),
    (∀ a, ∀ i ∉ Set.range j, w495069 P j a i ≠ 0) ∧ ∀ o ∉ Set.range j, ∀ a₀ a₁, a₀ ≠ a₁ →
      ∀ i ∉ insert o (Set.range j), v739766 P j o a₀ a₁ i ≠ 0 ∧
        ∀ i' ∉ insert o (Set.range j), i' ≠ i → P.pd (.inr i') (v455516 P j o a₀ a₁ i) = 0

def w976850 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ 𝓑 : v354052 k K, 𝓑.v374654 → Nonempty 𝓑.v185394 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M), ∃ Γ₁ : Finset P.L, ∀ η > (0 : ℝ),
      ∃ (S Γ : Finset P.L) (Ξ : M → Finset P.L) (c : 𝓑.v185394 → P.L) (h : M → P.L) (m : 𝓑.v185394 → ℕ)
        (e : 𝓑.v185394 → 𝓑.v185394 → ℕ) (n N : ℕ), (∀ g ∈ S, g ∈ P.v121055 (Set.range Sum.inl)) ∧
        (∀ i, ∀ u ∈ Ξ i, u ∈ P.v121055 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) ∧
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.v185394 * m a) ∧ (∀ i, h i ≠ 0) ∧ 0 < n ∧
        ∀ (F : Type) [Field F] (z : v294081 P.L F), w451606 z Γ → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ g ∈ Γ₁, w (z.val g) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w326854 w N (z.val (h i)) (μ i ^ n * ν ^ (η * n))) ∧
            ((∀ i l, w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)⁻¹) ≤ μ i) → ∀ a i,
              w326854 w N (z.val (c a * w495069 P j a i ^ m a))
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ (η * m a)))) ∧
          (IsNonarchimedean w → (∀ g ∈ S, w (z.val g) ≤ 1) → (∀ i a, w (z.val (v821038 P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ n) ∧
              ∀ a b, w (z.val (c a * w006719 P j a b ^ m a)) ≤ ∏ b', μ (j b') ^ e a b')

def w762384 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ 𝓑 : v354052 k K, 𝓑.v374654 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M))
    (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394), o ∉ Set.range j → a₀ ≠ a₁ → ∃ (Γ₁ : Finset P.L) (C₁ : ℝ), 0 ≤ C₁ ∧
      ∀ η > (0 : ℝ), ∀ w457383 : Finset K, (∀ u ∈ w457383, 𝓑.D u ≠ 0) → ∃ (S₀ Γ : Finset P.L) (Ξ w264715 : M → Finset P.L) (C : ℝ),
        0 ∉ S₀ ∧ (∀ g ∈ S₀, g ∈ P.v121055 (Set.range Sum.inl)) ∧ w971137 (P.pd ∘ Sum.inr) Ξ ∧
        w971137 (P.pd ∘ Sum.inr) w264715 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.L F) (S : Finset P.L)
          (E H : ℝ), w451606 z Γ → S₀ ⊆ S → 0 ≤ E → 0 ≤ H → (∀ g ∈ Γ₁, ht (z.val g) ≤ H) →
          v721114 (P.pd ∘ Sum.inr) z S Ξ E → v721114 (P.pd ∘ Sum.inr) z S w264715 E →
            (∀ i, v721114 (fun _ : Unit => P.pd (.inr i)) z S (fun _ => w457383.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
              (C₁ * (E + η * H) + C)) ∧
            ∀ i i', i ∉ insert o (Set.range j) → i' ∉ insert o (Set.range j) →
              (∀ a, ht (z.val (v455516 P j o a₀ a i)) ≤ C₁ * (E + η * H) + C) ∧
                ht (z.val (v739766 P j o a₀ a₁ i / v739766 P j o a₀ a₁ i')) ≤ C₁ * (E + η * H) + C

def w295165 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ (𝓑 : v354052 k K) (G : k[X][X]) (y : K), 𝓑.v374654 → w887255 G 𝓑.t y → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394), o ∉ Set.range j → a₀ ≠ a₁ →
    w236986 k K + 2 * n (w236986 k K) ^ 2 + 2 ≤ Fintype.card M →
      ∃ G' : P.L[X][X], v405209 (G.map (mapRingHom (algebraMap k P.L))) G' ∧ w027929 G' (n (w236986 k K)) ∧
        ∀ l l', (G'.coeff l).coeff l' ∈ adjoin ℚ {g | ∃ i i' a, i ∉ insert o (Set.range j) ∧
          i' ∉ insert o (Set.range j) ∧ (g = v455516 P j o a₀ a i ∨ g = v739766 P j o a₀ a₁ i / v739766 P j o a₀ a₁ i')}

def w885911 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → w030724 F K → 2 ≤ w236986 F K → w887255 (G.map (mapRingHom (algebraMap F₀ F))) t y →
    w027929 G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + v319926 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def v870906 (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∀ η > (0 : ℝ), ∃ (C₁ : ℝ) (N : ℕ),
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → w030724 F K → w236986 F K = g →
    w887255 (G.map (mapRingHom (algebraMap F₀ F))) t y → w027929 G (n g) → v319926 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), w887255 (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ w027929 G' (n g) ∧
        v319926 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * v319926 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def w643253 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def w933725 : Prop := v665907.w543407 → v234420
def w899320 : Prop := v155653 → w480386
def w633038 : Prop := w922596 → w771593
def w240422 : Prop := w394520 → w389901 → v748001 → v155653 → w726977
def w090293 : Prop := v155653 → v231799
def w010542 : Prop := v665907.w260402 → w049730
def w679809 : Prop := w187995 → w441203
def w029952 : Prop := w394520 → w389901 → ∀ n, w544233 n → w016441 n
def w216668 : Prop := w866641 → ∀ 𝒟 err, w389554 𝒟 err → v298554 𝒟 err
def w437526 : Prop := w389901 → v748001 → w049730 → v741303
def w440462 : Prop := w389901 → w963766 → w398081
def w731911 : Prop := w389901 → w963766 → w855826 → w433320 → w525946 → w849874 →
  w939783 → w530654 → w264127 → w976850
def w444066 : Prop := w398081 → v748001 → w976850 → w762384
def w918127 : Prop := w922596 → w389901 → w963766 → w398081 → w726977 → w293232 →
  ∀ n, w544233 n → w295165 n
def w110772 : Prop := v234420 → w771593 → w726977 → w394520 → v155653 → v741303 → v665907.w260402 →
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → v298554 𝒟 err → w885911 𝒟 err
def w052174 : Prop := v234420 → w771593 → w726977 → w394520 → w389901 → w692618 → w871276 →
  w480386 → v231799 → v741303 → w762384 → v665907.w260402 → ∀ n, w295165 n →
    ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → v298554 𝒟 err → v870906 n 𝒟 err
def w174792 : Prop := w441203 → w643253 → ∀ n, w016441 n →
  (∀ d, w885911 {d} fun C L => C * (1 + L)) → (∀ d, v870906 n {d} fun C L => C * (1 + L)) → v998863
def w916351 : Prop := w441203 → ∀ n, w016441 n →
  (w885911 Set.univ fun C L => C * (1 + L)) → (v870906 n Set.univ fun C L => C * (1 + L)) → w306612
def w826663 : Prop := w643253 → w306612 → w919933
def w823247 : Prop := w441203 → w643253 → ∀ n, w016441 n →
  (∀ d, w885911 {d} fun C L => L + C) → (∀ d, v870906 n {d} fun C L => L + C) → w301606
def w006580 : Prop := w441203 → w301606 → w944194

theorem w172393 {n : ℕ → ℕ} (compare : w441203) (facts : w643253) (model : w016441 n)
    (w719260 : ∀ 𝒟 err, w389554 𝒟 err → v298554 𝒟 err)
    (w865349 : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → v298554 𝒟 err → w885911 𝒟 err)
    (key : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → v298554 𝒟 err → v870906 n 𝒟 err)
    (field : w174792) (w822533 : w916351) (w817902 : w826663) (degree : w823247)
    (w284285 : w006580) : v918386 := by
  have weak : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => C * (1 + L) := fun L hL _ _ h =>
    mul_le_mul_of_nonneg_right h (by linarith)
  have w771921 : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => L + C := fun L _ _ _ h => by simpa using h
  refine ⟨fun h => field compare facts n model (fun d => w865349 _ _ weak (w719260 _ _ (h d)))
    fun d => key _ _ weak (w719260 _ _ (h d)), fun h => ?_, fun h => ?_⟩
  · have hs := w822533 compare n model (w865349 _ _ weak (w719260 _ _ h)) (key _ _ weak (w719260 _ _ h))
    exact ⟨hs, w817902 facts hs⟩
  · have hd := degree compare facts n model (fun d => w865349 _ _ w771921 (w719260 _ _ (h d)))
      fun d => key _ _ w771921 (w719260 _ _ (h d))
    exact ⟨hd, w284285 compare hd⟩

end w387988.w897473

import P.M33133
import P.M45545

set_option autoImplicit false
noncomputable section
namespace w258468.C
open IntermediateField Set GT Module Submodule Filter
open w803620 (w046856 w159674 w558847 w170348 w968590 w497402 w988133 w387038 v021549 w588642 w141995 w345036 w927134 w220459 w369767 Box w993584 w345090 w194778 v775441 v810589 ht v857391 v657442 v163401)
open w258468.P (w056814 w116281)
open w955610 (Over)
open w740347.w196953.J (w707046)
open Fintype (card)
open w848704 (w687479)
open scoped Classical
section w395860
variable {k K M σ ι κ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def w608293 (m : ℕ) : Submodule k K := span k {g | w141995 D μ m (fun _ => 1) g}
def Lw (m : ℕ) : Prop := 0 < m ∧ ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧ g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ w608293 D μ m
def w841755 (w : ℕ) (b : ι → K) (O : ValuationSubring K) : ℕ := max 1 (sInf {r | 0 < r ∧ ∀ i, w056814 D (fun _ => r) O w (b i) 1})
def v844034 [Algebra K M] [Algebra k M] (y : M) (c : ℕ) : Submodule k M := span k {f | ∃ a ≤ c, ∃ g ∈ w608293 D μ a, f = algebraMap K M g * y ^ a}
def w380270 (Θ : K) (O : ValuationSubring K) : Prop := w927134 k O ∧ ∀ g, w588642 D O 1 g 1 → O.valuation g ≤ O.valuation Θ
def w391041 (F : Type) [Field F] [Algebra F K] (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) : Prop := ∀ O, w927134 F O → ∀ j, 1 ≤ O.valuation (f j) →
  w056814 D 0 O m (f j * Θ ^ m) 1 ∧ ((∀ i, b i ∈ O) → w588642 D O m (f j * Θ ^ m) 1)
def w526082 (h : σ → K) : K := w707046 D h / ∏ i, h i
def w189078 (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) (A : Set K) : Prop := range f ⊆ A ∨ ∃ (ε l : K) (h : σ → K) (B : ℕ), w707046 D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧
  (∀ i, l ^ B * h i ∈ A ∧ l ^ B / h i ∈ A) ∧ ∀ a ∈ insert 1 (range f), a / (ε * w526082 D h / Θ) ^ m ∈ A
def w691164 (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) {N : ℕ} (x : Fin N → K) : Prop := 1 ∈ range x ∧ adjoin k (range x) = ⊤ ∧ ∃ (q : ℕ) (X : Fin q → K),
  (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ w189078 D Θ b m f ((· / X i) '' range x)) ∧ ∀ c, ∃ e, v657442 k x ^ (c + e) ≤ v657442 k (X ^ c) * v657442 k x ^ e
structure w751243 {F : Type} [Field F] [Algebra F K] (Θ : K) (x : ι → K) (Ψ : ℕ → ℕ → Submodule F K) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ 1 ∈ Ψ 1 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d')
  ext : ∀ (v : σ → K) (P : MvPolynomial σ k) g n r c c' d, w707046 D v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * w526082 D v / Θ ∈ Ψ c' (r * d) → g * w526082 D v / Θ ∈ Ψ (c + 1) d
def pull (j : K →+* M) (O : ValuationSubring M) : ℕ := if ∀ a, j a ∈ O then 1 else μ (O.comap j)
variable (k)
def w049370 : Prop := ∃ T : Finset K, ∀ O, w927134 k O → (∀ t ∈ T, t ∈ O) → μ O = 1
def w219439 (A : Finset K) (u : σ → K) (i : σ) (O : ValuationSubring K) : Prop := w220459 k O u i ∧ w369767 O (u i) ∧ w116281 k A u ∧ (∀ a ∈ A, a ∈ O) ∧ ∀ O', (∀ a ∈ A, a ∈ O') → w220459 k O' u i → O' = O
end w395860
def w189009 (p : ∀ (k K M σ : Type) [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M] [Algebra k M] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → M →
    (Option σ → Derivation k M M) → Prop) : Prop := w988133 fun k K M _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D (y : M) E, w387038 (k := k) z D →
  adjoin K {y} = ⊤ → w387038 (k := k) (Option.elim · y (algebraMap K M ∘ z)) E → p k K M σ D y E
def w309057 (k : Type) [Field k] (p : ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (O : ValuationSubring L), (O →+* S) →
    (σ → L) → σ → (σ → Derivation k L L) → (τ → Derivation k S S) → Prop) : Prop := ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (O : ValuationSubring L) (φ : O →+* S) u i E (ε : {j // j ≠ i} ≃ τ) (w : τ → S) Δ, Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → w387038 (k := k) u E → w220459 k O u i → w369767 O (u i) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w (ε j)) → w387038 (k := k) w Δ → p L S σ τ O φ u i E Δ
def v413262 (v : Prop) (n B : ℕ) : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra w687479 k] μ l, v021549 w687479 k → (v → v775441 k K) → card σ = n → (∀ O, 0 < μ O) → w049370 k μ → Lw D μ l → ∃ m ≤ B, Lw D μ m

def w605964 : Prop := w558847 fun k K _ _ _ _ _ _ _ D => (∀ μ m, (∀ g, g ∈ w608293 D μ m ↔ w141995 D μ m (fun _ => 1) g) ∧ (w049370 k μ → (w608293 D μ m).FG) ∧ ((∀ O, 0 < μ O) → ∀ g ∈ w608293 D μ m, w345036 D m g) ∧
    (0 < m → w608293 D μ m ≠ ⊥ → Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ w608293 D μ m, ∃ g' ∈ w608293 D μ m, a = g / g'}) K → Lw D μ m)) ∧
  (∀ (ι : Type) [Finite ι] (b : ι → K), ∀ w > 0, w049370 k (w841755 D w b) ∧ ((∀ i, w345036 D w (b i)) → ∀ i, b i ∈ w608293 D (w841755 D w b) w)) ∧
  ∀ (F τ : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (y : τ → K) D', w387038 (k := F) y D' →
    ∃ c ≠ (0 : K), ∀ O, w927134 F O → ∀ m g γ, w588642 D' O m (g * c ^ m) γ ↔ w588642 D O m g γ
def w491596 : Prop := ∀ n B, v413262 True n B → v413262 False n B
def w364420 : Prop := w170348 fun k F _ K _ _ _ _ _ _ _ _ j => v775441 k K → v810589 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', w387038 (k := k) z D → w387038 (k := F) (j ∘ z) D' →
  (∀ μ m, w049370 k μ → w608293 D' (pull μ j.toRingHom) m = span F (j '' w608293 D μ m)) ∧ ∀ (ι : Type) [Finite ι] (b : ι → K) μ', ∀ w > 0, (∀ O, 0 < μ' O) → (∀ i, j (b i) ∈ w608293 D' μ' w) →
    (∀ i, w345036 D w (b i)) ∧ ∀ m, ∀ g ∈ w608293 D (w841755 D w b) m, j g ∈ w608293 D' μ' m
def w867926 : Prop := w189009 fun _ _ M _ _ _ _ _ _ _ _ _ D y E => ∀ μ, ∃ (𝒱 : Set (ValuationSubring M)) (I : ValuationSubring M), (∀ O ∈ insert I 𝒱, w380270 E (y ^ 2)⁻¹ O) ∧ w369767 I y⁻¹ ∧
  ∀ c f, f ∈ v844034 D μ y c ↔ (∀ O ∈ 𝒱, f ∈ O) ∧ I.valuation f ≤ I.valuation y ^ c
def w031809 : Prop := w189009 fun k K M _ _ _ _ _ _ _ _ _ D y E => ∀ w > 0, (∀ g, w345036 D w g → ∀ O, w927134 k O → (∃ a, algebraMap K M a ∉ O) → w056814 E (fun _ => w) O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w) 1) ∧
  ∀ (ι κ : Type) [Finite ι] (b : ι → K) (g : κ → K), ∀ m > 0, b ≠ 0 → (∀ i, w345036 D w (b i)) → (∀ j, g j ∈ w608293 D (w841755 D w b) m) →
    w391041 E k (y ^ 2)⁻¹ (fun i => algebraMap K M (b i) * y ^ w) m fun j => algebraMap K M (g j) * y ^ m

def w032523 : Prop := w309057 w687479 fun L S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (𝒱 : Set (ValuationSubring L)) (I : ValuationSubring L) (Θ y : L) (h : u i * Θ ∈ O) (F ι : Type) [Field F] [Algebra F S]
  [Fintype ι] (x : ι → O), (∀ U ∈ insert I 𝒱, w380270 E Θ U) → w369767 I y⁻¹ → φ ⟨u i * Θ, h⟩ ≠ 0 → range (algebraMap F S) ⊆ v163401 φ {a | ∀ U ∈ insert I 𝒱, a ∈ U} → ∃ Ψ : ℕ → ℕ → Submodule F S,
    w751243 Δ (φ ⟨_, h⟩) (φ ∘ x) Ψ ∧ ∀ c d, (Ψ c d : Set S) = v163401 φ {f | (∀ U ∈ 𝒱, U.valuation f ≤ ht (fun i => (x i : L)) U ^ d) ∧ I.valuation f ≤ I.valuation y ^ c * ht (fun i => (x i : L)) I ^ d}
def w981201 : Prop := w497402 fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ _ D Δ => ∀ N (x : Fin N → K) (Ψ : ℕ → ℕ → Submodule F S) (ι κ : Type) (Θ a : K) (b : ι → K) (f : κ → K) m w lam W,
  w751243 Δ (algebraMap K S Θ) (algebraMap K S ∘ x) Ψ → Θ ≠ 0 → w691164 D Θ b m f x → (∀ i, algebraMap K S (b i) ∈ Ψ w 0) → w345090 (Ψ (lam * W) 0) (algebraMap K S a) ξ W →
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d
def w786125 : Prop := w558847 fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite ι] [Finite κ] (Θ : K) (b : ι → K) (f : κ → K), ∀ m > 0, Θ ≠ 0 → w391041 D F Θ b m f → ∀ O : ValuationSubring K, Over F O → w189078 D Θ b m f O
def w692986 : Prop := w558847 fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite κ] (Θ : K) (b : ι → K) (f : κ → K) m, (∀ O : ValuationSubring K, Over F O → w189078 D Θ b m f O) → ∃ (N : ℕ) (x : Fin N → K), w691164 D Θ b m f x
def w335149 (p : ∀ (k K M σ F : Type) [Field k] [Field K] [Field M] [Field F] [Algebra k K] [Algebra K M] [Algebra k M] [Algebra k F] [Algebra F M] [Fintype σ] [DecidableEq σ],
    (σ → Derivation k K K) → (ValuationSubring K → ℕ) → M → (Option σ → Derivation k M M) → Prop) : Prop := w189009 fun k K M σ _ _ _ _ _ _ _ _ D y E => ∀ [Algebra w687479 k] μ l (F : Type) [Field F]
  [Algebra k F] [Algebra F M] [IsScalarTower k F M], v021549 w687479 k → v775441 k K → (∀ O, 0 < μ O) → w049370 k μ → Lw D μ l → p k K M σ F D μ y E
def w329354 : Prop := w189009 fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ l, w049370 k μ → Lw D μ l → (∀ c c', (v844034 D μ y c).FG ∧ v844034 D μ y c * v844034 D μ y c' ≤ v844034 D μ y (c + c')) ∧ ∃ J > 0,
  w194778 k (v844034 D μ y (2 * l * J) : Set M) ∧ ∀ i > 0, l * (i * J) ^ (card σ + 1) ≤ (card σ + 1).factorial * finrank k (v844034 D μ y (2 * l * J) ^ i :)
def w280370 : Prop := w335149 fun k _ M _ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ lam, ∀ W > 0, Box k F (v844034 D μ y (lam * W) : Set M) (2 * W) →
  (Function.Surjective (algebraMap F M) → Algebra.IsAlgebraic (adjoin k (v844034 D μ y (lam + 1) : Set M)) M) ∧ ∀ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → M) (f : κ → M) w, ∀ m > 0,
    (∀ i, b i ∈ v844034 D μ y w) → w391041 E F (y ^ 2)⁻¹ b m f → ∃ w', ∀ J, ∃ θ ≠ (0 : M), ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), θ * g ∈ span F (v844034 D μ y ((lam + 1) * m * W * J + w') : Set M)

def w455496 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w : ℕ), w049370 k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) → ∃ (N : ℕ) (x : Fin N → K)
  (𝒢 : Set (ValuationSubring K)), (∀ O ∈ 𝒢, ∃ c, w544874 k x σ O c) ∧ {O ∈ 𝒢 | μ O = 0}.Finite ∧ ∀ m g, (∀ O ∈ 𝒢, w056814 D μ O m g 1) → g ∈ w608293 D μ m
def w383113 : Prop := w159674 fun k K σ _ _ _ _ _ => (∀ O (u : σ → K) i (T : Finset K), w220459 k O u i → w369767 O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, w219439 k A u i O) ∧
  ∀ N (x : Fin N → K), ∀ a ≠ (0 : K), {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ c, w544874 k x σ O c}.Finite
def w243879 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w l e : ℕ) (T : ValuationSubring K → Finset K), w049370 k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) →
  Lw D μ l → (∃ i, Transcendental k (b i)) → (∀ O, ∀ t ∈ T O, t ∈ O) → ∃ (O : ValuationSubring K) (u : σ → K) (i : σ) (A : Finset K) (m : ℕ) (t : K), 0 < m ∧ μ O = 0 ∧ w219439 k A u i O ∧ T O ⊆ A ∧
    (∀ U, w927134 k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧ w141995 D μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ e) t ∧ O.valuation (t * u i ^ m) = O.valuation (w707046 D u) ^ m
def w783174 : Prop := ∀ (k : Type) [Field k] [CharZero k], w309057 k fun L _ _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (A : Finset L) μ g, ∀ m > 0, w219439 k A u i O → w049370 k μ → (∀ U, w927134 k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) →
  w141995 E μ m (fun U => (ht (Subtype.val : A → L) U)⁻¹) g → (∀ U ≠ O, w927134 k U → w056814 E (fun _ => m) U m g 1 ∧ ((∀ a ∈ A, a ∈ U) → w588642 E U 1 (u i)⁻¹ 1)) ∧ ∃ h, w345036 Δ m (φ ⟨u i ^ m * g, h⟩)
def w398963 {k L S σ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} (φ : O →+* S) (π : L) (E : σ → Derivation k L L)
    (μ : ValuationSubring L → ℕ) (m : ℕ) : Set S := v163401 φ ((π ^ m * ·) '' w608293 E μ m)
def w931128 : Prop := ∀ (L S : Type) [Field L] [Field S] (O : ValuationSubring L) (φ : O →+* S), Function.Surjective φ → IsLocalHom φ → ∃ (O' : ValuationSubring (RatFunc L)) (φ' : O' →+* RatFunc S),
  Function.Surjective φ' ∧ IsLocalHom φ' ∧ O'.comap (algebraMap L (RatFunc L)) = O ∧ (∀ π, w369767 O π → w369767 O' (algebraMap L (RatFunc L) π)) ∧ (∃ h, φ' ⟨RatFunc.X, h⟩ = RatFunc.X) ∧
    ∀ a : O, ∃ h, φ' ⟨algebraMap L (RatFunc L) (a : L), h⟩ = algebraMap S (RatFunc S) (φ a)
def w745613 : Prop := ∀ (k : Type) [Field k] [Algebra w687479 k], w309057 k fun _ S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ μ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → S) (g : κ → S), ∀ w > 0, ∀ m > 0, v021549 w687479 k → μ O = 0 → b ≠ 0 →
  (∀ j, b j ∈ w398963 φ (u i) E μ w ∧ w345036 Δ w (b j)) → w194778 k (range b) → (∃ c ≠ 0, c ∈ w398963 φ (u i) E μ (w + 1)) → (∀ j, g j ∈ w608293 Δ (w841755 Δ w b) m) →
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ v657442 k g ^ J, c * p ∈ w398963 φ (u i) E μ (a + m * J)
def w496632 : Prop := ∀ (k : Type) [Field k] [Algebra w687479 k], w309057 k fun _ S _ τ _ _ _ _ _ _ _ _ O φ u i E _ => ∀ μ (z : τ → S) (g c : S) a w, ∀ m > 0, v021549 w687479 k → μ O = 0 → (∀ U ≠ O, 0 < μ U) → IsTranscendenceBasis k z → g ≠ 0 → c ≠ 0 →
  (∀ j ≤ 1, ∃ c' ≠ 0, c' ∈ w398963 φ (u i) E μ (w + j)) → (∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, c * (g ^ J * p) ∈ w398963 φ (u i) E μ (a + m * J)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), h * p ∈ w398963 φ (u i) E μ ((card τ + 3) * m + 1)
def v003300 : Prop := ∀ d B, v413262 False d B → w558847 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra w687479 k] (Θ : K) (b : Option σ → K), ∀ w > 0, v021549 w687479 k → card σ = d + 1 → Θ ≠ 0 → (∀ o, w345036 D w (b o * Θ ^ w)) →
  (IsTranscendenceBasis k fun i => b (some i) / b none) → ∃ m > 0, m ≤ (d + 4) * B ∧ ∃ f : σ → K, IsTranscendenceBasis k f ∧ w391041 D k Θ b m f

def w811979 : Prop := w335149 fun _ _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ d B : ℕ, v413262 False d B → d < card σ → Algebra.trdeg F M = (d + 1 : ℕ) → ∃ (w q : ℕ) (b : Fin q → M) (f : Fin (d + 1) → M),
  ∃ m > 0, m ≤ (d + 4) * B ∧ (∀ i, b i ∈ v844034 D μ y w) ∧ IsTranscendenceBasis F f ∧ w391041 E F (y ^ 2)⁻¹ b m f
def w246220 : Prop := w558847 fun k K σ _ _ _ _ _ ξ D => ∀ J ≠ (0 : K), ∀ i₀, let γ := fun i => ξ i * D i J / J; 2 ≤ Algebra.trdeg (adjoin k (range γ)) K →
  ∃ a ≠ (0 : σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : K) * γ i = c
def w485410 : Prop := w189009 fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ c, (∀ O, 0 < μ O) → Algebra.IsAlgebraic (adjoin k (v844034 D μ y c : Set M)) M → ∃ m ≤ 2 * (1 + (card σ + 1) * c), Lw D μ m
def w554994 : Prop := w558847 fun k K σ _ _ _ _ _ f _ => ∀ N (V : Set K), ∀ θ ≠ (0 : K), (∀ g ∈ span k (insert 1 (range f)) ^ (card σ * N), θ * g ∈ V) → Box k K V N
def w018890 : Prop := w335149 fun k _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y _ => ∀ d B t w N : ℕ, v775441 F M → Algebra.trdeg F M = d → d ≤ card σ → 0 < B → (∀ d', d = d' + 1 → v413262 False d' B) → 0 < w → w ≤ t * N →
  Box k F (v844034 D μ y w : Set M) N → ∃ m ≤ 32 * (card σ + 3) ^ 3 * B * t, Lw D μ m
def w915899 {k K : Type} [Field k] [Field K] [Algebra k K] (U : Submodule k K) (T : ℕ) : Prop := ∀ (E : IntermediateField k K) (q : ℕ), Algebra.trdeg k E = q → ∀ i > 0,
  finrank k (U ^ i :) ≤ (T * i + 1) ^ q * v857391 E ((U ^ i :) : Set K)
def w554657 : Prop := w968590 fun _ _ _ _ _ _ τ U => ∀ T, w993584 τ U T → w915899 U T
def w310173 : Prop := w046856 fun k K _ _ _ => v021549 k K → v775441 k K → ∀ n : ℕ, Algebra.trdeg k K = n → 0 < n → ∀ U : Submodule k K, U.FG → w194778 k (U : Set K) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧
  v775441 F K ∧ ∃ j > 0, ∃ T > 0, ∃ j' > 0, ∃ N, w915899 (U ^ j) T ∧ Box k F ((U ^ (j * j') :) : Set K) N ∧ T * j' ≤ 2 ^ (2 * (n + 2) ^ 2) * N
def w108477 : Prop := w046856 fun k K _ _ _ => v021549 k K → v775441 k K → ∀ n : ℕ, Algebra.trdeg k K = n → ∀ (U : Submodule k K) (τ : ℕ → ℝ), U.FG → U ≠ ⊥ → w194778 k (U : Set K) → (∀ d, 0 < τ d) → Antitone τ →
  (∀ (F : IntermediateField k K) (d j N : ℕ), v775441 F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j) →
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ d ∈ Finset.range n, (n * 2 ^ (2 * (n + 2) ^ 2) * i / τ d + 1)
def w922810 : Prop := ∀ (n : ℕ) (b : ℕ → ℕ), Monotone b → 0 < b 0 → (∀ d < n, v413262 False d (b d)) → v413262 True n (2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ Finset.range n, b d)
def w866334 : Prop := ∀ n, v413262 False n (2 ^ 2 ^ (n + 10))
def w026154 : Prop := w558847 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra w687479 k] μ l, v021549 w687479 k → (∀ O, 0 < μ O) → Lw D μ l → ∀ m ≥ (card σ + 2) * (l + 1) ^ 2, w194778 k (w608293 D μ m : Set K)
def w566471 : Prop := w872511.w206550
def w591753 : Prop := w872511.w206550 → w872511.w380666
def w878625 : Prop := w803620.v006515 → w872511.w206550 → w872511.w208750
end w258468.C

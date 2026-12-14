module
public import P.M08593
public import P.M77983

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v786994
open NumberField Module w351061 Filter MvPolynomial

def w339979 : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def w189488 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : w946322 U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det

def w172363 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : w946322 U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.v665907 x

def w577268 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : w946322 U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : v294081 K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)

def w295670 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : w946322 U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.v665907 y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0

def w147478 : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)

def w306177 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → w850248.w101243 κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def w197327 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (w568087 : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), w568087.FG ∧ (⊤ : IntermediateField w568087 K₀).FG ∧ IsTranscendenceBasis w568087 T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ w568087, j x ∈ κ

def w283361 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (w568087 : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis w568087 T₀ → (∀ x ∈ w568087, j x ∈ κ) → w850248.w101243 w568087 D₀ T₀ →
    w850248.w101243 κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def w416564 : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = w440787 (some (e w)) x

open Classical in
def w504534 : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', w449595 j u a b' = ∑ᶠ w, (Real.log (w440787 w (j (b w))) -
    w.elim 0 fun q => if ∃ k, w440787 w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def w007424 : Prop := w339979 → w188345
def w968005 : Prop := w339979 → w189488 → w172363
def w911888 : Prop := w189488 → w577268
def w462022 : Prop := w189488 → w295670
def w186184 : Prop := w850248.w469660 → w306177 ∧ w283361
def w625638 : Prop := w866641 → w172363 → w147478 → w306177 → w605869
def w345037 : Prop := w416564 → w504534
def w926339 : Prop :=
  w189488 → w577268 → w295670 → w197327 → w283361 → w504534 → w949818

theorem w092482 (dual : w866641) (ext : w850248.w469660) (height : w339979) (value : w189488)
    (generated : w147478) (constants : w197327) (w473136 : w416564) (w210473 : w007424)
    (w373745 : w968005) (points : w911888) (relation : w462022) (w072832 : w186184)
    (w793227 : w625638) (sum : w345037) (gate : w926339) :
    w188345 ∧ w605869 ∧ w949818 :=
  ⟨w210473 height, w793227 dual (w373745 height value) generated (w072832 ext).1,
    gate value (points value) (relation value) constants (w072832 ext).2 (sum w473136)⟩

end w439130.V.w564828.v786994

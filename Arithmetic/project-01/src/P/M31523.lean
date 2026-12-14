module
public import P.M38007

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828
open Fintype (card)

def w495671 {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ) : ℝ :=
  logHeight fun I : Fin m → ν => (B.submatrix id I).det

def w640368 {ν : Type} [Fintype ν] (W : Submodule ℚ (ν → ℚ)) (h : ℝ) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row ∧ Submodule.span ℚ (Set.range B.row) = W ∧
    w495671 B ≤ h

def w415962 {K κ : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (ℓ : List κ) (g : K) : K :=
  ℓ.foldr (fun i x => v i x) g

def w221518 {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K) (j : ℕ) : Submodule K (ν → K) :=
  Submodule.span K {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = w415962 v ℓ ∘ Ψ}

namespace Germ
variable (𝒢 : Germ ℚ) {ι κ ν : Type} [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (j : ℕ)

def w796810 : Submodule ℚ (ν → ℚ) := Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = 𝒢.z.val ∘ w415962 v ℓ ∘ Ψ}

def w553024 : Prop := ∀ w, ∃ (m : ℕ) (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ), m ≤ card ν ∧
  (∀ x ∈ w221518 v Ψ j, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b) ∧ (∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.w796810 v Ψ j) ∧
  (∀ i l, ∃ (k : ι) (c : ℤ), b i l + c = f k ∧ w440787 w (𝒢.z.val (f k)) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)
end Germ

def w185718 : Prop := ∀ (k : Type) [Field k] (m n : ℕ) (B : Matrix (Fin m) (Fin n) k), LinearIndependent k B.row →
  (∀ c : ℕ, 0 < c → c ≤ n ^ 2 → (c : k) ≠ 0) →
    ∃ i : ℕ, i ≤ n ^ 2 ∧ (B * Matrix.of fun (l : Fin n) (j : Fin m) => ((l : ℕ) : k) ^ (j : ℕ) * (i : k) ^ (l : ℕ)).det ≠ 0

def w874488 : Prop := ∀ (ν : Type) [Fintype ν] (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row →
  ∃ 𝒬 : Finset (Matrix ν (Fin m) ℤ), 𝒬.card ≤ 2 * card ν ^ 2 + 2 ∧
    (∀ Q ∈ 𝒬, (∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2)) ∧ (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ i l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ w495671 B + 5 * card ν ^ 3) ∧
    ∀ w, ∃ Q ∈ 𝒬, (∀ i l, w440787 w (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)

def w036209 : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.w131981 a X L 4 → card ν ≤ a → j ≤ a → 𝒢.v810589 X L v →
  (∀ l, 𝒢.w799124 X L (Ψ l)) → (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, 𝒢.w799124 X (L + w353121 a 3) (w415962 v ℓ (Ψ l))) ∧
    ∃ (m : ℕ) (ℓ : Fin m → List κ), (∀ i, (ℓ i).length < j) ∧
      Submodule.span 𝒢.K (Set.range fun i => w415962 v (ℓ i) ∘ Ψ) = w221518 v Ψ j ∧
      (LinearIndependent ℚ fun i => 𝒢.z.val ∘ w415962 v (ℓ i) ∘ Ψ) ∧
      Submodule.span ℚ (Set.range fun i => 𝒢.z.val ∘ w415962 v (ℓ i) ∘ Ψ) = 𝒢.w796810 v Ψ j

def w052756 : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.w131981 a X L 5 → 4 * card ν ^ 4 ≤ a → j ≤ a → 𝒢.v810589 X L v →
  (∀ l, 𝒢.w799124 X L (Ψ l)) → w640368 (𝒢.w796810 v Ψ j) h → ∃ (n : ℕ) (f : Fin n → 𝒢.K),
    𝒢.v502187 (4 * card ν ^ 4) X (L + w353121 a 5) f ∧ (∀ k, logHeight₁ (𝒢.z.val (f k)) ≤ h + 5 * card ν ^ 3) ∧
      𝒢.w553024 f v Ψ j

def w692677 : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, w415962 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.w553024 f v Ψ i) → 0 ≤ ε →
  (∀ i, w403795 w ε (𝒢.z.val ∘ f) ((E * 𝒢.w581994 v f) i)) → (∀ l, w440787 w (𝒢.z.val (Ψ l)) ≤ M) →
  ∀ ℓ : List κ, ℓ.length ≤ j → ∃ x : ν → ℚ,
    x - 𝒢.z.val ∘ w415962 (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.w796810 v Ψ ℓ.length ∧
      ∀ l, w440787 w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length

def w504899 : Prop := ∀ (ν τ : Type) [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (ψ : ν → ℚ) (δ : ℝ), ψ ≠ 0 →
  0 < δ → (∀ w M, (∀ l, w440787 w (ψ l) ≤ M) → ∀ t, n t < j → ∃ y : ν → ℚ,
    y - x t ∈ Submodule.span ℚ (x '' {t' | n t' < n t}) ∧ ∀ l, w440787 w (y l) ≤ M * (w.elim δ fun _ => 1) ^ n t) →
  ∃ (m : ℕ) (t : Fin m → τ), (∀ i, n (t i) < j) ∧ LinearIndependent ℚ (x ∘ t) ∧
    Submodule.span ℚ (Set.range (x ∘ t)) = Submodule.span ℚ (x '' {t' | n t' < j}) ∧
      w495671 (Matrix.of (x ∘ t)) ≤ m * logHeight ψ + (∑ i, n (t i) : ℕ) * Real.log δ + card ν ^ 2

def w908917 : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (ε : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, w415962 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.w553024 f v Ψ i) → 0 < ε →
  (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.z.val ∘ Ψ ≠ 0 → w654520 (𝒢.z.val ∘ f) (𝒢.w581994 v f) ε →
    let m := Module.finrank ℚ (𝒢.w796810 v Ψ (j + 1))
    ∃ p : ℕ, (∀ j₀, (m - j₀ ^ card κ) * j₀ ≤ p) ∧
      w640368 (𝒢.w796810 v Ψ (j + 1)) (m * logHeight (𝒢.z.val ∘ Ψ) + p * Real.log (card ν * ε) + card ν ^ 2)

def w861595 : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.w131981 a X L 5 → card ν ≤ a → 0 < j → j < a → 𝒢.v810589 X L v →
  (∀ l, 𝒢.w799124 X L (Ψ l)) → w640368 (𝒢.w796810 v Ψ j) h → 𝒢.w796810 v Ψ j = 𝒢.w796810 v Ψ (j + 1) → 𝒢.w796810 v Ψ j ≠ ⊤ →
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧
      ∀ l, 𝒢.w799124 X (L + w353121 a 5) (y l) ∧ logHeight₁ (𝒢.z.val (y l)) ≤ h ∧ ∀ i, v i (y l) = 0

def w499962 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k h j₀ X L r : ℕ) (J : ℝ) (ι ν : Type) [Fintype ι] [Fintype ν] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 0 < k → k ≤ a → a + 16 * card ν ^ 6 * (h + 1) ≤ a' →
  2 * j₀ ^ r ≤ card ν → 2 * h * k < j₀ → 𝒢.w262278 a' X L (L + w353121 a' 6) J → 𝒢.v752461 a X L J f → 𝒢.v810589 X L v →
  LinearIndependent ℚ (𝒢.w581994 v f).row → (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.v502187 a' X L Ψ →
  logHeight (𝒢.z.val ∘ Ψ) ≤ h * J → 𝒢.w430408 a' X (L + w353121 a' 6) J f v (J / k) ∨
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧ ∀ l, 𝒢.w799124 X (L + w353121 a' 6) (y l) ∧
      logHeight₁ (𝒢.z.val (y l)) ≤ (card ν * h + 1 : ℕ) * J ∧ ∀ i, v i (y l) = 0

def w801586 : Prop := v131027.w110534 → w357287 → w185718 → w874488
def w929608 : Prop := w311652 → w573378 → w036209
def w382028 : Prop := w311652 → w573378 → w874488 → w036209 → w052756
def w003821 : Prop := v131027.w110534 → w638648 → w692677
def w679791 : Prop := v131027.w110534 → w504899
def w797420 : Prop := w692677 → w504899 → w908917
def w695003 : Prop := w311652 → w573378 → w036209 → w861595
def w689602 : Prop := w870039 → w311652 → w036209 → w052756 → w908917 → w861595 → w499962
def w407811 : Prop := w357287 → w311652 → w573378 → w017817 → w499962 → w147087

end w439130.V.w121505

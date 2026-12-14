import P.M09459
import P.M86687
import P.M81242
import P.M84017

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module Matrix w439130.V.v817492 w439130.V.w618655 w439130.v896959
open w439130.w966260.w930355 (v721114)
open w351061 (ht)
open Fintype (card)

section
variable {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ}

def v354052 {ι : Type} {r : ℕ} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r) ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def w398864 (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (Λ : ℝ) : Prop :=
  ∃ (r : ℕ) (Γ : Matrix (Fin r) σ F) (m : 𝓞 F), (∀ z : σ → F, ∃ y y', z = y ᵥ* A.submatrix id .inl + y' ᵥ* Γ) ∧ m ≠ 0 ∧
    w168457 m ≤ Λ ∧ (∀ w : FinitePlace F, v354052 x A (Γ * V) fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, v354052 x A (Γ * V) fun t => w t ≤ Real.exp Λ

def w176860 {ι : Type} (N : ℕ) (Λ : ℝ) (x : ι → F) (Z : Matrix (Fin s) ι F) : Prop :=
  (∀ (w : InfinitePlace F) a l, w (Z a l / x l) ≤ Real.exp Λ) ∧ ∀ w : FinitePlace F,
    (w N ≠ 1 → ∀ a l, w (N * (Z a l / x l)) ≤ 1) ∧ (w N = 1 → ∀ q : ℕ, q.Prime → w q < 1 →
      ∃ (U : Matrix (Fin s) (Fin s) F) (a₀ : Option (Fin s)), w U.det = 1 ∧ ∀ a l,
        (some a ≠ a₀ → w ((U * Z) a l / x l) ≤ 1) ∧ w (q * ((U * Z) a l / x l)) ≤ 1 ∧
          (w (x l) = 1 → w (q * ((U * Z) a l / x l)) < 1))
end

def v794786 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ)
  (e : Fin s ↪ σ) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r + finrank ℚ F ≤ a → a ≤ L → 2 ≤ X →
  (∀ l, x l ≠ 0) → (∀ i, v992012 (size L) (ρ i)) → v732650 ρ x V → A = A.submatrix id .inl * V →
  A.submatrix id (.inl ∘ e) = 1 → (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    v721114 X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
  let S := size (L + w353121 a 4)
  w536890 (2 ^ S) (x ∘ .inl) ∨ (∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ v721114 (X ^ 2 ^ S) S H ∧
    aeval (x ∘ .inl ∘ e) H = 0) ∨ w398864 x V A (2 ^ S * Real.log X)

def w474340 : Prop := ∀ (F σ ι : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (s N : ℕ)
  (Λ Λ' : ℝ) (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (C : Matrix (Fin s) (Fin s) F),
  0 < N → 0 ≤ Λ → 0 ≤ Λ' → A = A.submatrix id .inl * V → C.det ≠ 0 → w398864 x V A Λ → w176860 N Λ' x (C * A) →
  ∀ (a : InfinitePlace F → σ → σ ⊕ ι) (b : FinitePlace F → σ → σ ⊕ ι), (∀ w, w015344 x V (a w) ≠ 0) →
    (∀ w, w015344 x V (b w) ≠ 0) → w449595 (w015344 x V) (fun I s => x (I s)) a b ≤
      Real.log |(discr F : ℝ)| + finrank ℚ F * card σ * (Real.log N + Λ' + 2 * Λ + card σ)

section
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))

def w982677 {K : Type} [Field K] [CharZero K] (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ w972680.v896987 (algebraMap ℚ K ∘ c) t ϑ 𝒮.W ∧ 𝒮.v703907 (algebraMap ℚ K ∘ c) t ϑ ∧
    𝒮.v724479 (algebraMap ℚ K ∘ c) t ϑ = ξ

def w618537 {F : Type} [Field F] [NumberField F] (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (z : γ → F) (Λ : ℝ) : Prop := 𝒮.w679957 ρ c t ϑ z ∧ ∀ I v, 𝒮.v015178 c t ϑ I ≠ 0 →
  (∀ j, 𝒮.w481404 c t ϑ (Sum.elim z v) (I j) = 0) → ∀ l,
    (∀ w : FinitePlace F, (∀ I', w (𝒮.v015178 c t ϑ I') ≤ w (𝒮.v015178 c t ϑ I)) → w (𝒮.w481404 c t ϑ (Sum.elim z v) l) ≤ 1) ∧
    ∀ w : InfinitePlace F, (∀ I', w (𝒮.v015178 c t ϑ I') ≤ w (𝒮.v015178 c t ϑ I)) →
      w (𝒮.w481404 c t ϑ (Sum.elim z v) l) ≤ Real.exp Λ

def w827155 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (N : ℕ) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (n : ℕ) (y : Finset E) (z : Fin (card σ) → γ → E), ∃ q t₀ w741417,
    𝒮.v052466 ρ (algebraMap ℚ E ∘ c) n z q t₀ w741417 ∧ finrank ℚ E ≤ N ∧ y.card ≤ N ∧ (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N ∧
      (∀ x ∈ y, ht x ≤ h) ∧ (∀ b k, z b k ∈ y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def w628193 (c : γ → ℚ) (z : Fin (card σ) → γ → ℤ) : Prop := ∃ (E : Type) (_ : Field E) (_ : CharZero E)
  (t₀ : Fin s → E) (w741417 : E), 𝒮.v703907 (algebraMap ℚ E ∘ c) t₀ w741417 ∧
    𝒮.v862333 (algebraMap ℚ E ∘ c) t₀ w741417 fun b k => (z b k : E)
end

def w210773 {E : Type} [Field E] (b : ℝ) (x : E) : Prop := IsIntegral ℤ x ∧ ∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b

def w004022 : Prop := ∀ (F γ ι : Type) [Field F] [CharZero F] [Fintype γ] [Fintype ι] (𝒢 : Germ F) (a X L : ℕ)
  (c : γ → ℚ) (y : ι → 𝒢.K) (P : MvPolynomial (γ ⊕ ι) ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ a + 1 → card γ ≤ size L →
  (∀ k, ht (c k) ≤ size L * Real.log X) → (∀ l, 𝒢.w799124 X L (y l)) → v992012 (size L) P →
    𝒢.w799124 X (L + w353121 a 2) (w021680 (algebraMap ℚ 𝒢.K ∘ c) y P)

def w406089 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ)
  (e : Fin s ↪ σ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.w131981 a X L 2 → 𝒢.v502187 a X L ξ →
  ξ ∘ .inl ∘ e = 𝒢.T ∘ j → ∃ (γ : Type) (_ : Fintype γ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
    𝒮.v074912 0 (size (L + 2 * w353121 a 2)) ∧ (∀ k, ht (c k) ≤ size (L + 2 * w353121 a 2) * Real.log X) ∧
      𝒢.w799124 X (L + 3 * w353121 a 2) ϑ ∧ w982677 𝒮 c (𝒢.T ∘ j) ϑ ξ ∧ ∀ ρ, (∀ i, aeval ξ (ρ i) = 0) → 𝒮.v225906 ρ c e

def w372431 : Prop := ∀ (F γ σ : Type) [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F)
  (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
  𝒢.w131981 a X L 3 → 𝒢.v502187 a X L ξ → 𝒮.v074912 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) → 𝒢.w799124 X L ϑ →
  w982677 𝒮 c (𝒢.T ∘ j) ϑ ξ → let c' := algebraMap ℚ F ∘ c; let t := 𝒢.z.val ∘ 𝒢.T ∘ j
    𝒮.v703907 c' t (𝒢.z.val ϑ) ∧ 𝒮.v724479 c' t (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ ∧
    (∀ i l, 𝒮.w481404 c' t (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l = 𝒢.w581994 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l)) ∧
    ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
      (𝒮.v862333 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
        𝒮.v862333 c' t (𝒢.z.val ϑ) fun b k => (z b k : F)

def w053988 : Prop := ∀ (K γ σ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) (z : Fin (card σ) → γ → ℤ),
  w982677 𝒮 c t ϑ ξ → w628193 𝒮 c z → 𝒮.v862333 (algebraMap ℚ K ∘ c) t ϑ fun b k => (z b k : K)

def w074103 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (x : σ → F) (ϑ : F),
  finrank ℚ F ≤ g → (card σ + r + 1) ^ (card σ + 1) ≤ a → 𝒮.v074912 ρ g → 𝒮.v225906 ρ c e →
  𝒮.v703907 (algebraMap ℚ F ∘ c) (x ∘ e) ϑ → 𝒮.v724479 (algebraMap ℚ F ∘ c) (x ∘ e) ϑ ∘ .inl = x →
    w536890 (2 ^ G g) x ∨ w827155 𝒮 ρ c (2 ^ G g) (2 ^ G g * (1 + ∑ k, ht (c k)))

def w884049 : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (h : ℝ) (y : Finset E),
  finrank ℚ E ≤ N → y.card ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) →
    ∃ D : ℕ, 0 < D ∧ Real.log D ≤ (N + 2) ^ 4 * h ∧ ∀ x ∈ y, w210773 ((N + 2) ^ 4 * h) (D * x)

def w807110 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E] (s r N : ℕ)
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (w741417 : E) (b : ℝ), 1 ≤ b →
  finrank ℚ E ≤ N → (∀ i k, w210773 b (z i k)) → 𝒮.v862333 c t₀ w741417 z →
    ∃ (ω : Fin (card σ) → E) (i : Fin (card σ) → Fin (card σ)) (z' : Fin (card σ) → γ → ℤ),
      (∀ p, w210773 (N * b) (ω p) ∧ ∀ k, (z' p k : ℚ) = Algebra.trace ℚ E (ω p * z (i p) k) ∧
        ht (z' p k : ℚ) ≤ (2 * N + 1) * b) ∧ 𝒮.v862333 c t₀ w741417 fun p k => (z' p k : E)

def w857623 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] (s r n N D : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (z : Fin (card σ) → γ → E) q t₀ w741417 (b : ℝ)
  (ω : E) (i : Fin (card σ)) (z' : γ → ℤ) (t : Fin s → F) (ϑ : F), 𝒮.v052466 ρ (algebraMap ℚ E ∘ c) n z q t₀ w741417 →
  finrank ℚ E ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ b → 0 < D → Real.log D ≤ b →
  (∀ I l k α, w210773 b (D * (q i I l k).coeff α)) → w210773 (N * b) ω →
  (∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * (D * z i k))) → 𝒮.v703907 (algebraMap ℚ F ∘ c) t ϑ →
    w618537 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z' k) ((3 * N + 3) * b)

def w012596 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r N : ℕ)
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ), 1 ≤ h → w827155 𝒮 ρ c N h → ∃ z : Fin (card σ) → γ → ℤ,
    (∀ b k, ht (z b k : ℚ) ≤ 3 * (N + 2) ^ 5 * h) ∧ w628193 𝒮 c z ∧ ∀ (F : Type) [Field F] [NumberField F]
      (t : Fin s → F) (ϑ : F), 𝒮.v703907 (algebraMap ℚ F ∘ c) t ϑ →
        ∀ b, w618537 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z b k) (3 * (N + 2) ^ 5 * h)

def w985353 : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r : ℕ) (e : Fin s ↪ σ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) ρ (c : γ → F) (t : Fin s → F) (ϑ : F) (z : Fin (card σ) → γ → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F) (Λ : ℝ), let x := 𝒮.v724479 c t ϑ
  0 ≤ Λ → (∀ l, x l ≠ 0) → v732650 ρ x V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i l, 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) → 𝒮.v862333 c t ϑ z →
  (∀ b, w618537 𝒮 ρ c t ϑ (z b) Λ) → w398864 x V A Λ

def w200339 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ) (e : Fin s ↪ σ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r ≤ a → a ≤ L → 2 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i, v721114 X (size L) (ρ i)) → v732650 ρ x V → A = A.submatrix id .inl * V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    v721114 X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
    ∃ (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.v502187 a X (L + w353121 a 1) ξ ∧ 𝒢.z.val ∘ ξ = x ∧
      ξ ∘ .inl ∘ e = 𝒢.T ∘ j ∧ (∀ i, aeval ξ (ρ i) = 0) ∧ (𝒢.w131981 a X L 3 → ∀ i, 𝒢.w581994 𝒢.D ξ (j i) = A i)

def w323005 : Prop := w311652 → w004022
def w032948 : Prop := w575420 → (∀ a, v717933 a (w522146 a)^[729]) → w311652 → v834387 → w004022 → w406089
def w287485 : Prop := v262029.w988133.v645707.w564701 → w311652 → w573378 → w004022 → w372431
def w166415 : Prop := w575420 → v734797.v518328 → v734797.w512530 → ∀ a G G', v155653 a G G' →
  w370811 a G → w610724 a G → w170519 a G → w074103 a G'
def w284562 : Prop := w884049 → w807110 → w857623 → w012596
def w246683 : Prop := w311652 → w716025 → w768274 → w200339
def w201844 : Prop := w575420 → w311652 → w200339 → w406089 → w372431 → w053988 →
  (∀ a, w074103 a (w522146 a)^[9 ^ 5]) → w012596 → w985353 → v794786
def w452515 : Prop := w564828.v879065.w735649 → w474340

end w439130.V.w121505

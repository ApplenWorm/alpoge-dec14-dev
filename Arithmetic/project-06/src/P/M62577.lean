import P.M71333
import P.M67967

noncomputable section
namespace w439130.v262029.v819083.w623282
open MvPolynomial NumberField Module w439130.V w439130.V.w618655 w439130.V.v817492
open w439130.v274497 (w588642 v319926 w984033 v645707)
open w351061 (ht)
open Fintype (card)

def w257444 : Prop := ∀ (K γ σ τ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ → K) (l : σ ⊕ Fin r) (w : τ → K)
  (g₀ : ℕ) (φ : γ ⊕ Fin s → τ), w ∘ φ = Sum.elim c t → ∀ ζ : γ → τ, w ∘ ζ = z → ∀ i : τ,
  w596923 g₀ 𝒮.W → w596923 g₀ 𝒮.B → w596923 g₀ (𝒮.A l) → w913216 g₀ w ϑ → 𝒮.v703907 c t ϑ →
  w913216 (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.w481404 c t ϑ (Sum.elim z 0) l)

def w438540 : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (r : ℕ) (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), w588642 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ,
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → ∀ (𝒮 : w156643 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.v724479 c t ϑ = x →
  (∀ j l, 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ (z' : Fin (card σ) → γ → F) (Λ : ℝ), 0 ≤ Λ → 𝒮.v862333 c t ϑ z' →
  (∀ b, 𝒮.w679957 ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.v015178 c t ϑ I ≠ 0 →
    (∀ j, 𝒮.w481404 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.v015178 c t ϑ I') ≤ w (𝒮.v015178 c t ϑ I)) →
        w (𝒮.w481404 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.v015178 c t ϑ I') ≤ w (𝒮.v015178 c t ϑ I)) →
        w (𝒮.w481404 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ) →
  v645707 𝓛 c₀ x A (fun b l => x l * 𝒮.w481404 c t ϑ (Sum.elim (z' b) 0) l) Λ

def w230798 : Prop := v734797.v518328 → ∀ (a : ℕ) (G G' : ℕ → ℕ), v155653 a G G' →
  w370811 a G → w170519 a G → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] [Fintype ι] [Fintype κ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : w156643 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (ϑ : F) (x : σ ⊕ Fin r → F)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card σ + r ≤ a → 𝒮.v074912 ρ (G g) → 𝒮.v225906 ρ c e →
  𝒮.v703907 c (fun i => x (.inl (e i))) ϑ → 𝒮.v724479 c (fun i => x (.inl (e i))) ϑ = x →
  card ι ≤ G (G (G g)) → (∀ i, v992012 (G (G (G g))) (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (z : Fin (card σ) → γ → S) q t₀ w741417,
    𝒮.v052466 ρ c (G (G g)) z q t₀ w741417 → v734797.w721449 Y c) →
  w536890 (2 ^ G' g) (x ∘ .inl) ∨ v734797.w721449 Y (algebraMap F (AlgebraicClosure F) ∘ c)

def w636391 : Prop := v734797.w512530 → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (s r n M : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, v992012 M (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (y : ι → S), (∀ i, aeval (Sum.elim c y) (Y i) = 0) →
    ∃ (z : Fin (card σ) → γ → S) (q : _) (t₀ : _) (w741417 : S), 𝒮.v052466 ρ c n z q t₀ w741417 ∧
      (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)) →
  v734797.w721449 Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (y : Finset E) (z : Fin (card σ) → γ → E)
    (q : _) (t₀ : _) (w741417 : E), 𝒮.v052466 ρ (algebraMap F E ∘ c) n z q t₀ w741417 ∧
    finrank F E ≤ v734797.w429958 M M ^ M ∧ y.card ≤ M ∧
    (∀ u ∈ y, ht u ≤ v734797.w429958 M M ^ 3 * (1 + ∑ j, ht (c j))) ∧ (∀ b k, z b k ∈ y) ∧
    ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def w067994 (G : ℕ → ℕ) (g m r s : ℕ) : ℕ :=
  v734797.w429958 (G (G (G g))) (G (G (G g))) ^ G (G (G g)) + G (G (G g)) +
    (G (G g) + 1) ^ ((m + r) ^ s + 1)

def w057446 (G : ℕ → ℕ) (g m r s : ℕ) (S e₀ : ℝ) : ℝ :=
  ((w067994 G g m r s : ℝ) + 2) ^ 6 *
    ((v734797.w429958 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) + e₀)

def w692921 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), v155653 a G G' → ∀ (g m r s : ℕ) (H e₀ S : ℝ), s ≤ m →
  (m + r + 1) ^ (m + 1) ≤ a → 1 ≤ H → 0 ≤ e₀ → 0 ≤ S → S ≤ G g * (G g * H) →
  w057446 G g m r s S e₀ ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * (H + |w057446 G g m r s S e₀|) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * H ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀)

def w472545 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), v155653 a G G' → ∀ (F γ σ : Type) [Field F] [NumberField F]
  [Fintype γ] [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), (card σ + r + 1) ^ (card σ + 1) ≤ a →
  w588642 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ, (∀ i, 𝓛.ρ i = rename .inr (ρ i)) →
  ∀ (𝒮 : w156643 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F) (Λ₀ Λ : ℝ),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.v074912 ρ (G g) → 0 ≤ Λ₀ → Λ₀ ≤ Λ → (∀ k, ht (c k) ≤ Λ) → 𝒮.v703907 c t ϑ →
  𝒮.v724479 c t ϑ = x → w913216 (G g) (Sum.elim c x) ϑ →
  (∀ j l, 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ z' : Fin (card σ) → γ → F, (∀ b k, ht (z' b k) ≤ Λ₀) → 𝒮.v862333 c t ϑ z' →
  (∀ b, 𝒮.w679957 ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.v015178 c t ϑ I ≠ 0 →
    (∀ j, 𝒮.w481404 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.v015178 c t ϑ I') ≤ w (𝒮.v015178 c t ϑ I)) →
        w (𝒮.w481404 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.v015178 c t ϑ I') ≤ w (𝒮.v015178 c t ϑ I)) →
        w (𝒮.w481404 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ₀) →
  w984033 𝓛 c₀ x A (G' g) Λ

def w710782 : Prop := w472545 → w230798 → w636391 → w692921 →
  w439130.v819083.w623282

end w439130.v262029.v819083.w623282

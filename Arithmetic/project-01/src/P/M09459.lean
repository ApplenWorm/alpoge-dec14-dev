module
public import P.M93015
public import P.M61112
public import P.M77983
public import P.M95839

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V.w618655
open w439130.V.w564828 (w440787)
open Fintype (card)

structure w156643 (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace w156643
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def v074912 (g : ℕ) : Prop := card γ ≤ g ∧ w596923 g 𝒮.W ∧ w596923 g 𝒮.B ∧ (∀ l, w596923 g (𝒮.A l)) ∧
  ∀ i, v992012 g (ρ i)

def v724479 (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S := w930919 c t ϑ (𝒮.A l) / w930919 c t ϑ 𝒮.B

def v703907 (t : Fin s → S) (ϑ : S) : Prop := w930919 c t ϑ 𝒮.W = 0 ∧ w930919 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧
  ∀ l, 𝒮.v724479 c t ϑ l ≠ 0

def v739766 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * w930919 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - w930919 c t ϑ (Polynomial.derivative f) * d 𝒮.W / w930919 c t ϑ (Polynomial.derivative 𝒮.W)

def w481404 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.v739766 c t ϑ z (𝒮.A l) / w930919 c t ϑ (𝒮.A l) - 𝒮.v739766 c t ϑ z 𝒮.B / w930919 c t ϑ 𝒮.B

def v015178 (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

def v225906 (e : Fin s ↪ σ) : Prop := ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
  𝒮.v703907 (algebraMap S S' ∘ c) t ϑ → (∀ i, aeval (𝒮.v724479 (algebraMap S S' ∘ c) t ϑ) (ρ i) = 0) ∧
    ∀ j, 𝒮.v724479 (algebraMap S S' ∘ c) t ϑ (.inl (e j)) = t j

def w679957 (t : Fin s → S) (ϑ : S) (z : γ → S) : Prop := ∀ i, ∑ l, aeval (𝒮.v724479 c t ϑ) (pderiv l (ρ i)) *
  (𝒮.v724479 c t ϑ l * 𝒮.w481404 c t ϑ (Sum.elim z 0) l) = 0

def v862333 (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) : Prop := ∀ v : σ → S, ∃ (y : Fin s → S) (y' : Fin r' → S),
  ∀ i, v i = 𝒮.w481404 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i)

def v052466 (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (w741417 : S) :
    Prop := (∀ b I l k, (q b I l k).totalDegree ≤ n) ∧ 𝒮.v703907 c t₀ w741417 ∧ 𝒮.v862333 c t₀ w741417 z ∧
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap S S' ∘ c
    𝒮.v703907 c' t ϑ → ∀ b, 𝒮.w679957 ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.v015178 c' t ϑ I ≠ 0 →
      let v := 𝒮.w481404 c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
      (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
        ∑ k, aeval (fun I' => 𝒮.v015178 c' t ϑ I' / 𝒮.v015178 c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end w156643

variable (a : ℕ) (G : ℕ → ℕ)

def w159231 : Prop := ∀ (g s : ℕ) (κ K ι : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] [Finite ι]
  (t : Option (Fin s) → K) (W den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ)
  (f : Option ι → K), s ≤ a → W ≠ 0 → W.totalDegree ≤ g → aeval t W = 0 → den.totalDegree ≤ g → aeval t den ≠ 0 →
  (∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) → AlgebraicIndependent κ (t ∘ some) →
  IsIntegral (Algebra.adjoin κ (Set.range (f ∘ some))) (f none) → ∃ q : Polynomial (MvPolynomial ι κ), q.Monic ∧
    q.natDegree ≤ G g ∧ (∀ k, (q.coeff k).totalDegree ≤ G g) ∧ q.eval₂ (aeval (f ∘ some)).toRingHom (f none) = 0

def w370811 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (s r g : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) ρ (e : Fin s ↪ σ) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), card σ + r ≤ a →
  𝒮.v074912 ρ g → 𝒮.v225906 ρ c e → 𝒮.v703907 c t ϑ → AlgebraicIndependent ℚ (𝒮.v724479 c t ϑ ∘ .inl) →
    ∃ (z : Fin (card σ) → γ → Ω), ∃ q t₀ w741417, 𝒮.v052466 ρ c (G g) z q t₀ w741417

def w610724 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r n g : ℕ)
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) ρ, s ≤ card σ → (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.v074912 ρ g →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ G g ∧ (∀ i, v992012 (G g) (Y i)) ∧
    ∀ (S : Type) [Field S] [CharZero S] (c : γ → S),
      (∀ (z : Fin (card σ) → γ → S) q t₀ w741417, 𝒮.v052466 ρ c n z q t₀ w741417 → v734797.w721449 Y c) ∧
      ∀ y : ι → S, (∀ i, aeval (Sum.elim c y) (Y i) = 0) → ∃ (z : Fin (card σ) → γ → S), ∃ q t₀ w741417,
        𝒮.v052466 ρ c n z q t₀ w741417 ∧ (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)

def w170519 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) ρ
  (e : Fin s ↪ σ), card σ + r ≤ a → 𝒮.v074912 ρ g → ∃ (κ : Type) (_ : Fintype κ) (V : κ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ),
    (∀ i, v992012 (G g) (V i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (x : σ → S) (c : γ → S) (ϑ : S),
      (∃ y, ∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (V i) = 0) ↔
        𝒮.v225906 ρ c e ∧ 𝒮.v703907 c (x ∘ e) ϑ ∧ 𝒮.v724479 c (x ∘ e) ϑ ∘ .inl = x

def w864192 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E]
  (s r n N : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ w741417,
  𝒮.v052466 ρ (algebraMap ℚ E ∘ c) n z q t₀ w741417 → Module.finrank ℚ E ≤ N → y.card ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
    ∃ (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ), 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ (N + 2) ^ 6 * h ∧
      (∀ b k, ht (z' b k : ℚ) ≤ (N + 2) ^ 6 * h) ∧ 𝒮.v862333 (algebraMap ℚ E ∘ c) t₀ w741417 (fun b k => (z' b k : E)) ∧
      ∀ (t : Fin s → ℚ) (ϑ : ℚ), 𝒮.v703907 c t ϑ → ∀ b, 𝒮.w679957 ρ c t ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.v015178 c t ϑ I ≠ 0 → (∀ I', w440787 w (𝒮.v015178 c t ϑ I') ≤ w440787 w (𝒮.v015178 c t ϑ I)) →
        (∀ j, 𝒮.w481404 c t ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          w440787 w (m₀ * 𝒮.w481404 c t ϑ (Sum.elim (fun k => z' b k) v) l) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def w934016 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : v963597 σ r) (g : ℕ) (x : σ ⊕ Fin r → ℚ) V A
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a → (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.v074912 g → 𝓛.w588642 x V A →
  let t := fun i => x (.inl (𝓛.e i))
  w739731 (G g) (G g * 𝓛.v319926) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : w156643 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ),
    𝒮.v074912 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * 𝓛.v319926) ∧ 𝒮.v225906 ρ c 𝓛.e ∧ 𝒮.v703907 c t ϑ ∧ 𝒮.v724479 c t ϑ = x ∧
    w913216 (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin 𝓛.s → E) (w741417 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.v703907 (algebraMap ℚ E ∘ c) t₀ w741417 →
      𝒮.v862333 (algebraMap ℚ E ∘ c) t₀ w741417 (fun b k => (z b k : E)) →
        w739731 (G g) (G g * (𝓛.v319926 + |h|)) t ∨ 𝒮.v862333 c t ϑ fun b k => (z b k : ℚ)

def w287755 : Prop := v734797.w504890 → v074912.w234781 →
  ∀ a G G', v155653 a G G' → w159231 a G'
def w530017 : Prop := w850248.w791401 → w850248.w248227 → w850248.w469660 →
  ∀ a G G', v155653 a G G' → w159231 a G → w370811 a G'
def w790324 : Prop := ∀ a G G', v155653 a G G' → w610724 a G' ∧ w170519 a G'
def w964330 : Prop := w214750.v126221.w030355 → ∀ a G G', v155653 a G G' → w332159 G →
  w737740 a G → v717933 a G → w481856 G → w934016 a G'
def w623282 : Prop := v734797.v518328 → v734797.w512530 → w864192 → ∀ a G G', v155653 a G G' →
  w934016 a G → w370811 a G → w610724 a G → w170519 a G →
  w842788 a G' fun g => 2 ^ G' g

end w439130.V.v817492

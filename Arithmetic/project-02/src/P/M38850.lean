import P.M66492

noncomputable section

namespace w439130.w893729

open Module w902588
open scoped NNReal Classical

section

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def w036506 {S : w753444 L} (M : w289150 Ω F S) (P : Finset S.w931005) (w : Ω) : Set F :=
  {η | η ∈ X.R 2 0 ∧ w460837 X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ e, b e ≤ b w ∧ ∃ a ∈ M.v129527 β, ∃ a' ∈ M.v129527 β,
    η * M.gen X β ^ 2 - algebraMap Ω F e = M.par β * a + M.par (S.w224517 β) * a'}

variable (L) in
def w290225 {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : w753444 L) (M : w289150 Ω F S)
  (P : Finset S.w931005) (w : Ω), w740853 X b M P ∧ (∀ β ∈ P, M.w698470 b β w) ∧
    (2 * w236986 Ω F - 2) * drop (v386819 b (w036506 X b M P w))
      (v386819 b (w036506 X b M P w) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
        3 * ∑ β ∈ P, w553964 (b w) ^ 2 / M.v725453 β ≤ y + ε

end

def w273711 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω)
  (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → w076961 d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → w076561 C.X a η = 0) →
    ∀ φ : w267866 L t → ℝ, v114827 φ → (∀ b, w290225 L C.X b.1 ξ (φ b)) → C.w488808 ≤ v463997 φ

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K)

def w067722 {n : ℕ} (e : Fin n → K) (ν : ℕ) (t : ℕ → ℝ) (φ : K) : Prop :=
  ∃ c : Fin n → k, φ = ∑ j, c j • e j ∧ ∀ j : Fin n, j < ν → v (c j) ≤ t j

structure w739545 {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ) (m : ℕ → ℕ) (δ : ℝ) : Prop where
  wr : ∀ i i' l, w067722 v (G (2 * n₀ + n₁ + 1)) ν (fun j => Real.exp δ * v q ^ m j)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, ν ≤ i → w067722 v (G (2 * n₀ + n₁ + 1)) ν (fun _ => Real.exp δ * v q)
    (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

def w112670 : Prop := w000803 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = v908891 X b (u a) η) →
    w290225 L X β ξ ((2 * w236986 Ω F - 2) * v798554 (fun a => β a) b u r)

def w427034 : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  w000803 fun L Ω F _ _ _ _ _ X β s b => w236986 Ω F = g → ∀ (r ν : ℕ) (m : ℕ → ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (α δ θ : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    0 ≤ α → α ≤ 1 → 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = v908891 X b (u a) η) →
    v692232 (fun a => β a) X b n₀ n₁ G q ν u δ θ → w739545 (fun a => β a) X n₀ n₁ G q ν m δ →
      w290225 L X β ξ ((2 * g - 2) * (max θ (v798554 (fun a => β a) b u 1 - α * v918804 (fun a => β a) q) +
        v798554 (fun a => β a) b u r - v798554 (fun a => β a) b u 1) +
          3 * (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * v918804 (fun a => β a) q + A * δ)

def w350093 : Prop := w073076 ∧ w671344 ∧ w112670 ∧ w427034

end w439130.w893729

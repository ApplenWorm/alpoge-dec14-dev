import Mathlib
import P.M38332
import P.M22590

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H

open Metric Finset

noncomputable section

def w595827 (x : Fin 8 → ℤ) (β : Fin 8 → ℕ) : ℂ := ∏ j, ((x j : ℂ)) ^ (β j)

def ω (δ : ℕ) (β : Fin 8 → ℕ) : ℕ := ∑ j, β j * (δ + 1) ^ (j : ℕ)

def v035323 (y δ D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter
    (fun β => (Finset.univ.filter (fun j => δ ≤ β j)).card ≤ y)

def w118272 (J : Finset (Fin 8)) (D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ J → β j = 0)

def v750023 (z δ : ℕ) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : Prop :=
  ∀ J : Finset (Fin 8), J.card = z + 1 →
    ∃ G : MvPolynomial (Fin 8) ℂ, G ≠ 0 ∧ G.IsHomogeneous δ ∧
      G ∈ MvPolynomial.supported ℂ (J : Set (Fin 8)) ∧
        ∀ u ∈ U, MvPolynomial.eval (fun j => (x u j : ℂ)) G = 0

def mono {n : ℕ} (τ : ℂ → Fin n → ℂ) (x : ℂ → Fin 8 → ℤ) (β : Fin 8 → ℕ) (a : Fin n → ℕ)
    (u : ℂ) : ℂ :=
  w595827 (x u) β * ∏ k, τ u k ^ a k

def w133640 {n : ℕ} (τ : ℂ → Fin n → ℂ) (w421579 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (D E : ℕ)
    (S' : Finset (Fin n)) : Submodule ℂ (w421579 → ℂ) :=
  Submodule.span ℂ {f | ∃ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ a : Fin n → ℕ,
    (∀ k, k ∉ S' → a k = 0) ∧ (∀ k, a k ≤ E) ∧ f = fun u : w421579 => mono τ x β a (u : ℂ)}

def w702151 (s : Fin 2) (x : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => x ⟨4 * s.val + 2 * a.val + b.val, by
    have := s.isLt; have := a.isLt; have := b.isLt; omega⟩

def w358128 (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ m : ℤ, g = Matrix.scalar (Fin 2) m

def w248749 {n : ℕ} (τ : ℂ → Fin n → ℂ) (w421579 : Finset ℂ) (x : ℂ → Fin 8 → ℤ)
    (S' : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ p p' p'' : w421579 → ℂ, p ∈ w133640 τ w421579 x 1 1 S' ∧ p' ∈ w133640 τ w421579 x 1 1 S' ∧
    p'' ∈ w133640 τ w421579 x 1 1 S' ∧ (∀ u, p u ≠ 0) ∧
      ∀ u : w421579, p u * τ u v ^ 2 = p' u * τ u v + p'' u

def v195999 {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) : Finset (Fin n) := S ∩ {i, k, i', k'}

abbrev w998398 (m : ℕ) : Type := {J : Finset (Fin 8) // J.card = m}

abbrev w955148 (J : Finset (Fin 8)) (d : ℕ) : Type := ↥(w118272 J d)

def w511861 (z δ' : ℕ) (c : (J' : w998398 (z - 1)) → ℂ → w955148 J'.1 δ' → ℂ) (x : ℂ → Fin 8 → ℤ)
    (U : Set ℂ) : Prop :=
  ∀ J' : w998398 (z - 1), ∀ u ∈ U, ∑ α : w955148 J'.1 δ', c J' u α * w595827 (x u) α.1 = 0

def w882245 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (t : ℂ → ℂ)
    (ch : (a : ι) → ℂ → κ a → ℂ) : Prop :=
  (∀ u ∈ U, ‖t u‖ ≤ r) ∧
    (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
      (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
        (∀ a, ‖ch a 0‖ = 1) ∧
          ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def w708358 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (β : Fin 8 → ℕ) : ℂ :=
  ∏ j, ((x u j : ℂ) / (lam j : ℂ)) ^ (β j)

def w779918 (ε : ℝ) : ℕ := ⌈16 / ε⌉₊
def w826518 (δ' : ℕ) (ε : ℝ) : ℕ := 2 ^ 26 * δ' ^ 8 * w779918 ε - 1
def w607093 (δ' : ℕ) (ε : ℝ) : ℕ := 8 * w826518 δ' ε

def w351570 {n : ℕ} (P : w558414 n) (i k i' k' : Fin n) (X : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
    w626052 g (P.β u i) (P.β u k) ∧ w626052 g' (P.β u i') (P.β u k') ∧
      (i = k → w358128 g) ∧ (i' = k' → w358128 g')}

def w731741 : Prop :=
  ∀ (δ : ℕ) (β β' : Fin 8 → ℕ), (∀ j, β j ≤ δ) → (∀ j, β' j ≤ δ) → ω δ β = ω δ β' → β = β'

def w323488 : Prop :=
  ∀ y δ D : ℕ, 1 ≤ y → y ≤ 8 → 1 ≤ δ → (v035323 y δ D).card ≤ 2 ^ 8 * δ ^ 8 * (D + 1) ^ (y - 1)

def w158717 : Prop :=
  ∀ (J : Finset (Fin 8)) (E : ℕ), J.Nonempty → (E + 1) ^ (J.card - 1) ≤ (w118272 J (8 * E)).card

def v342601 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (w421579 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ), 1 ≤ δ →
    v750023 z δ (w421579 : Set ℂ) x → Module.finrank ℂ (w133640 τ w421579 x D 0 ∅) ≤ (v035323 z δ D).card

def w819509 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (w421579 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (S' : Finset (Fin n))
    (v : Fin n) (D E : ℕ), w248749 τ w421579 x S' v →
      Module.finrank ℂ (w133640 τ w421579 x D E (insert v S')) ≤
        2 * Module.finrank ℂ (w133640 τ w421579 x (D + E) (2 * E) S')

def w621704 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (w421579 : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (s : Fin 2)
    (i k v : Fin n) (S' : Finset (Fin n)),
    (v = i ∨ v = k) →
    (∀ u ∈ w421579, 0 < (τ u i).im ∧ 0 < (τ u k).im) →
    (∀ u ∈ w421579, w626052 (w702151 s (x u)) (τ u i) (τ u k)) →
    (i = k → ∀ u ∈ w421579, w358128 (w702151 s (x u))) →
    (i ≠ k → v = k → i ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ w421579, τ u i = w) →
    (i ≠ k → v = i → k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ w421579, τ u k = w) →
      w248749 τ w421579 x S' v

def w836303 : Prop :=
  ∀ (n : ℕ) (P : w558414 n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (w421579 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ v017302, P.β u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (w421579 : Set ℂ) ⊆ v017302 →
    (∀ u ∈ w421579, w626052 (w702151 0 (x u)) (P.β u i) (P.β u k)) →
    (∀ u ∈ w421579, w626052 (w702151 1 (x u)) (P.β u i') (P.β u k')) →
    (i = k → ∀ u ∈ w421579, w358128 (w702151 0 (x u))) →
    (i' = k' → ∀ u ∈ w421579, w358128 (w702151 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → v750023 z δ (w421579 : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (v195999 S i k i' k') ℂ,
        (∃ α ∈ w118272 J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ w421579, ∑ α ∈ w118272 J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : v195999 S i k i' k' => P.β u s) (Q α) * w595827 (x u) α = 0

def w678560 : Prop :=
  ∀ δ' m : ℕ, 1 ≤ δ' → ∃ Λ w288486 : ℝ, 1 ≤ Λ ∧ 0 < w288486 ∧
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℝ) (U : Set ℂ)
      (c : (J' : w998398 (z - 1)) → ℂ → w955148 J'.1 δ' → ℂ) (r η : ℝ) (t : ℂ → ℂ)
      (ch : (J' : w998398 (z - 1)) → ℂ → w955148 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : w998398 (z - 1), Fintype.card (w955148 J'.1 δ') ≤ m) →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ T) → w511861 z δ' c x U → w882245 c r η U t ch →
      r ≤ w288486 / 2 →
        ∃ lam : Fin 8 → ℝ, (∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) ∧
          ∀ (D n' : ℕ), ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D,
            ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
              (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 w288486)) ∧
              (∀ w ∈ ball (0 : ℂ) w288486, ∑ γ ∈ v035323 (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
              ∀ u ∈ U, ‖w708358 x lam u β - ∑ γ ∈ v035323 (z - 2) δ' D, φ γ (t u) * w708358 x lam u γ‖ ≤
                ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D

def w009958 : Prop :=
  ∀ δ' m : ℕ, ∀ ε : ℝ, 1 ≤ δ' → 0 < ε → ∃ w288486 : ℝ, 0 < w288486 ∧ ∃ w744651 : ℕ,
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℕ) (U : Set ℂ)
      (c : (J' : w998398 (z - 1)) → ℂ → w955148 J'.1 δ' → ℂ) (t : ℂ → ℂ)
      (ch : (J' : w998398 (z - 1)) → ℂ → w955148 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : w998398 (z - 1), Fintype.card (w955148 J'.1 δ') ≤ m) → w744651 ≤ T →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T : ℝ)) → w511861 z δ' c x U →
      w882245 c (w288486 * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (w607093 δ' ε : ℝ) + 2))) U t ch →
        v750023 (z - 1) (w607093 δ' ε) U x

def w717186 : Prop :=
  ∀ (n : ℕ) (P : w558414 n), ∃ C : ℝ, ∀ (X : ℝ) (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (i k : Fin n),
    1 ≤ X → u ∈ R → w626052 g (P.β u i) (P.β u k) → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ C * X ^ 2

def w862569 : Prop :=
  ∀ (n : ℕ) (P : w558414 n) (S₀ : Finset (Fin n)) (i k : Fin n), Indep P S₀ →
    (i ∈ S₀ ∨ P.e i = 0) → (k ∈ S₀ ∨ P.e k = 0) → (0 < P.e i ∨ 0 < P.e k) →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            w626052 g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → w358128 g)}.Finite ∧
        ({u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            w626052 g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → w358128 g)}.ncard : ℝ) ≤ C

def w003379 : Prop :=
  ∀ (n : ℕ) (P : w558414 n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ v017302, P.β u k₀ = w) → Indep P (v195999 S i k i' k') →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (w351570 P i k i' k' X).Finite ∧ ((w351570 P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

theorem w997840 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) :
    v943885 c r η U ↔ ∃ t ch, w882245 c r η U t ch := Iff.rfl

theorem w250534 (z δ : ℕ) (x : ℂ → Fin 8 → ℤ) : v750023 z δ ∅ x := by
  intro J w513829
  have w713276 : J.Nonempty := by
    rw [← Finset.card_pos, w513829]; omega
  obtain ⟨j, hj⟩ := w713276
  refine ⟨MvPolynomial.X j ^ δ, ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  · simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow δ
  · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.2 (by simpa using hj)) _
  · intro u hu; exact absurd hu (Set.notMem_empty u)

theorem w258469 (z δ : ℕ) (hz : 8 ≤ z) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : v750023 z δ U x := by
  intro J w513829
  have := J.card_le_univ
  simp at this
  omega

theorem w056943 (J : Finset (Fin 8)) (w513829 : J.Nonempty) (E : ℕ) :
    (w118272 J (8 * E)).Nonempty := by
  obtain ⟨j, hj⟩ := w513829
  refine ⟨Pi.single j (8 * E), ?_⟩
  simp only [w118272, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

example (x : Fin 8 → ℤ) : w702151 1 x 1 0 = x 6 := rfl

end

end w099071.H

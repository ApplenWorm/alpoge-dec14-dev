import P.M20063
import P.M44363
import P.M89925

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)
open w439130.E

variable [v074912]

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def w313708 (x : v167553 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + w164545 k / k ≤ w754010 x l ∧ (w754010 x l : ℝ) ≤ τ l + w164545 k / k + 3 / v074912.sz k) ∧
  (∀ i : Fin s, γ i + 2 * w164545 k ≤ w528054 x i)

open Classical in
def w551207 (x : v167553 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, w148637 k s (i + 1) (w528054 x i) + w591178 k s (i + 1) * w164545 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * w136913 k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * w136913 k s (i + 1) (x.2.2.1 i f) ≤ w591178 k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def w787071 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → w885911 ι κ φ n s k →
  k < v074912.sz k ∧ ∀ x : v167553 ι φ s k, (w834666 ι κ φ n s k x).v855993

def w928867 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (w371900 : ℕ → φ → ℝ),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ w371900 j f ∧ w371900 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * w371900 j f) →
    ∃ x : v167553 ι φ s k, w313708 x g τ γ ∧ w551207 x (fun i f => w371900 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (v074912.sz k : ℝ) ≤ w371900 i f)

def w933089 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    w313708 x g τ γ → (v074912.sz k : ℝ) ≤ N →
        ∀ (i : Fin s) (m : ℕ) (P : Fin m → v129527 (w080701.w702044 p) (fun _ : ι => n)),
    (m : ℝ) ≤ w591178 k s (i + 1) * N → (∀ a, P a ∈ w271546 p _ _ 1 k ⊓ w271546 p _ _ τ (γ i)) →
    ∀ R : v129527 (w080701.w702044 p) (w198376 ι κ φ n s),
        R ∈ w271546 p _ _ (w502878 (w591434 κ i)) (w762717 k s (i + 1) * N) →
      (∏ a, v602423 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        w240864 p (w198376 ι κ φ n s) (w080701.w702044 p) (fun l => (w980071 κ x i l : ℝ))
                (w148637 k s (i + 1) (w528054 x i) * N)

def w101724 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : v167553 ι φ s k), 1 ≤ k →
  ∀ l, (w834666 ι κ φ n s k x).τ l ≤ 1

end w439130.w949381.w391179

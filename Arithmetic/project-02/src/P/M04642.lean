import P.M42997
import P.M72764

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

def w292731 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι Unit s k) (N : ℝ),
    w313708 x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    w468242 k < p → (w468242 k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (w922812 k s (i + 1) N) → v129527 (w080701.w702044 p) (fun _ : ι => n)),
      (∀ a, P a ∈ w707803 p n k (w345619 p n ρ) τ γ (fun j (_ : Unit) => w199037 p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s), R ∈ w271546 p _ _ (w502878 (w591434 κ i)) (w762717 k s (i + 1) * N) →
        R ∈ w271546 p _ _ 1 (w197929 k s (i + 1) * N) →
        w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w120647 κ n x i)
          ((∏ a, v602423 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def w747698 : Prop := w609834 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) → w468242 k < p → (w468242 k : ℝ) ≤ N →
    ∀ (i : Fin s) (B : v174850 (fun _ : κ => n)) (A : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) (w231127 : ℝ),
      3 * w864701 k s * N < v957260 p 1 B → A ∈ w271546 p _ _ 1 w231127 → k * v957260 p 1 B + w231127 < N →
      w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w915440 κ n i ⊓ w493302 κ n)
        (v602423 (κ := κ) (φ := Unit) (s := s) p n
          (ev (w080701.w702044 p) (fun _ : κ => n) (w345619 p n ρ) (monomial B 1)) * A)

def w072739 : Prop := w609834 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (N : ℝ),
    w468242 k < p → (w468242 k : ℝ) ≤ N →
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) (w231127 : ℝ),
      0 ≤ gg → (gg + 3 * w864701 k s) * N < E → A ∈ w271546 p _ _ 1 w231127 → k * (E : ℝ) + w231127 < N →
      w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)
        (w915440 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + w864701 k s)))
        (v602423 (κ := κ) (φ := Unit) (s := s) p n (w199037 p _ _ (X (pl i))) ^ E * A)

def w635607 : Prop := w609834 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (N : ℝ),
    w468242 k < p → (w468242 k : ℝ) ≤ N →
    ∀ (i : Fin s) (C : v129527 (w080701.w702044 p) (fun _ : ι => n)) (A : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) (w671894 w231127 : ℝ),
      0 < (i : ℕ) → C ∈ w271546 p _ _ 1 w671894 → A ∈ w271546 p _ _ 1 w231127 → w671894 + w231127 < N →
      ∃ S : Finset (v174850 (fun _ : ι => n)), (∀ J ∈ S, v957260 p 1 J ≤ 2 * w864701 k s * N ∧
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w835798 (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              w271546 p _ _ 1 w671894 ∧
          ∀ i' : Fin s, i' < i → w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w835798 (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              w271546 p _ _ (w502878 (w591434 κ i')) (2 * w864701 k s * N)) ∧
        w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w915440 κ n i) (v602423 (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w835798 (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)

def w599863 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → v602423 (κ := κ) (φ := Unit) (s := s) p n (w199037 p _ _ (X (pl j))) ∈
      w271546 p (w198376 ι κ Unit n s) (w080701.w702044 p) 1 k) ∧
  ∀ B : v174850 (fun _ : κ => n), v602423 (κ := κ) (φ := Unit) (s := s) p n
      (ev (w080701.w702044 p) (fun _ : κ => n) (w345619 p n ρ) (monomial B 1)) ∈
    w271546 p (w198376 ι κ Unit n s) (w080701.w702044 p) 1 (k * v957260 p 1 B)

def w369062 : Prop := w609834 → w832637 → w933089 → w599863 → w747698 → w072739 → w635607 → w292731

end w439130.w906888.v285448

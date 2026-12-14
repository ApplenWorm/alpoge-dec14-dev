import P.M89925

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def w509259 (y : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ) (w : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))))
    (Q : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ w722469 p (w198376 ι κ φ n s) (w080701.w702044 p) N, (⟨Q, h⟩ : w722469 p (w198376 ι κ φ n s) (w080701.w702044 p) N) ∈ w465421 p _ N y w

variable (n) in
def w322426 (i : Fin s) (v : v973332 (fun _ : ι => n)) : v973332 (w198376 ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def w402490 (i : Fin s) : v129527 (w080701.w702044 p) (fun _ : ι => n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (w198376 ι κ φ n s) :=
  rename (w322426 (κ := κ) (φ := φ) n i)
def w660607 : w300491 p (w534253 ι κ φ s) (v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) := w317477 p (w198376 ι κ φ n s) (w080701.w702044 p)
def w835798 (i : Fin s) : w300491 p ι (v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) :=
  fun l => w660607 (κ := κ) (φ := φ) (n := n) p (.inl l) - w660607 (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

def w933089 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    w313708 x g τ γ → (w468242 k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → v129527 (w080701.w702044 p) (fun _ : ι => n)),
    (m : ℝ) ≤ w591178 k s (i + 1) * N → (∀ a, P a ∈ w271546 p _ _ 1 k ⊓ w271546 p _ _ τ (γ i)) →
    ∀ R : v129527 (w080701.w702044 p) (w198376 ι κ φ n s), R ∈ w271546 p _ _ (w502878 (w591434 κ i)) (w762717 k s (i + 1) * N) →
      (∏ a, v602423 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        w240864 p (w198376 ι κ φ n s) (w080701.w702044 p) (fun l => (w980071 κ x i l : ℝ)) (w148637 k s (i + 1) (w528054 x i) * N)

def w129761 : Prop := w335713 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    w468242 k < p → (w468242 k : ℝ) ≤ N → w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : v174850 (fun _ : κ => n)) (A : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) (w231127 : ℝ),
      3 * w864701 k s * N < v957260 p 1 B → A ∈ w271546 p _ _ 1 w231127 → k * v957260 p 1 B + w231127 < N →
      w509259 p N y' (w915440 κ n i ⊓ w493302 κ n) (v602423 (κ := κ) (φ := φ) (s := s) p n
        (ev (w080701.w702044 p) (fun _ : κ => n) (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c))
          (monomial B 1)) * A)

def w366746 : Prop := w335713 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    w468242 k < p → (w468242 k : ℝ) ≤ N → w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) (w231127 : ℝ),
      0 ≤ gg → (gg + 3 * w864701 k s) * N < E → A ∈ w271546 p _ _ 1 w231127 → k * (E : ℝ) + w231127 < N →
      w509259 p N y' (w915440 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + w864701 k s)))
        (v602423 (κ := κ) (φ := φ) (s := s) p n (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def w988078 : Prop := w335713 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ),
    w468242 k < p → (w468242 k : ℝ) ≤ N → w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : v129527 (w080701.w702044 p) (fun _ : ι => n)) (A : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) (w671894 w231127 : ℝ),
      0 < (i : ℕ) → C ∈ w271546 p _ _ 1 w671894 → A ∈ w271546 p _ _ 1 w231127 → w671894 + w231127 < N →
      ∃ S : Finset (v174850 (fun _ : ι => n)), (∀ J ∈ S, v957260 p 1 J ≤ 2 * w864701 k s * N ∧
          w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w835798 (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ w271546 p _ _ 1 w671894 ∧
          ∀ i' : Fin s, i' < i → w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w835798 (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              w271546 p _ _ (w502878 (w591434 κ i')) (2 * w864701 k s * N)) ∧
        w509259 p N y' (w915440 κ n i) (v602423 (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w835798 (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)

def w270486 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, v602423 (κ := κ) (φ := φ) (s := s) p n (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      w271546 p (w198376 ι κ φ n s) (w080701.w702044 p) 1 k) ∧
  ∀ B : v174850 (fun _ : κ => n), v602423 (κ := κ) (φ := φ) (s := s) p n
      (ev (w080701.w702044 p) (fun _ : κ => n) (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c)) (monomial B 1)) ∈
    w271546 p (w198376 ι κ φ n s) (w080701.w702044 p) 1 (k * v957260 p 1 B)

def w501882 : Prop := w335713 → w832637 → w933089 → w270486 → w129761 → w366746 → w988078 → w600746

end w439130.w949381

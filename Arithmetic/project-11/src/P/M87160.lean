import P.M09895

section

noncomputable section
namespace w403962.v823908
open scoped NNReal BigOperators
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

def w420976 : Prop :=
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  w084218 dep (w080701.w702044 p) (w664217 p (w080701.w702044 p) y) (w502878 T) θ ≤
    w084218 dep (w080701.w702044 p) (w664217 p (w080701.w702044 p) y') (w502878 T') θ

def w600693 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], w439130.w949381.w424983 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : v129527 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈
          w271546 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w439130.w949381.w424983 d n M) →
        Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) (w502878 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ w084218 dep K (w664217 p K fun l => eval z (Ξ l)) (w502878 T) θ'

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def w797570 (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def w658734 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n) (j : ℕ) :
        Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  w271546 p _ _ 1 k ⊓ w271546 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ w439130.w783971 p _ n k r ⊔ w439130.null p _ n k r τ γ U j) * w271546 p
        _ _ 1 k

end

def w300359 : Prop :=
    ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → w439130.v665907 k Q J F →
  w439130.v023688 (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime]
    (N : ℝ)
def w736890 (y : v819083 ι s (w300870 ι n s k) → w988133 ι κ φ s → ℤ)
    (w : w689164 (w439130.w667447 (w988133 ι κ φ s) (v819083 ι s (w300870 ι n s k))))
    (Q : v129527 (w080701.w702044 p) (w651953 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ w722469 p (w651953 ι κ φ n s) (w080701.w702044 p) N,
      (⟨Q, h⟩ : w722469 p (w651953 ι κ φ n s) (w080701.w702044 p) N) ∈ w439130.w949381.w465421 p _ N y w

variable (n) in
def w057757 (i : Fin s) (v : v973332 (fun _ : ι => n)) : v973332 (w651953 ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩

def w005523 (i : Fin s) :
    v129527 (w080701.w702044 p) (fun _ : ι => n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p)
    (w651953 ι κ φ n s) :=
  rename (w057757 (κ := κ) (φ := φ) n i)

def w510483 : w300491 p (w988133 ι κ φ s) (v129527 (w080701.w702044 p) (w651953 ι κ φ n s)) :=
    w317477 p (w651953 ι κ φ n s) (w080701.w702044 p)

def w212192 (i : Fin s) : w300491 p ι (v129527 (w080701.w702044 p) (w651953 ι κ φ n s)) :=
  fun l => w510483 (κ := κ) (φ := φ) (n := n) p (.inl l) -
      w510483 (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))

end

def w966416 : Prop := w420976 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : v819083 ι s (w300870 ι n s k) → w988133 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        w797570 p n y' (w193424 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : v174850 (fun _ : κ => n)) (A : v129527 (w080701.w702044 p) (w651953 ι κ φ n s))
        (w231127 : ℝ),
      3 * w004386 k s * N < v957260 p 1 B → A ∈ w271546 p _ _ 1 w231127 → k * v957260 p 1 B + w231127 < N →
      w736890 p N y' (w140159 κ n i ⊓ w534803 κ n)
          (w928214 (κ := κ) (φ := φ) (s := s) p n
        (ev (w080701.w702044 p) (fun _ : κ => n)
            (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c))
          (monomial B 1)) * A)

def w819789 : Prop := w420976 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : v819083 ι s (w300870 ι n s k) → w988133 ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        w797570 p n y' (w193424 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : v129527 (w080701.w702044 p) (w651953 ι κ φ n s)) (w231127 : ℝ),
      0 ≤ gg → (gg + 3 * w004386 k s) * N < E → A ∈ w271546 p _ _ 1 w231127 → k * (E : ℝ) + w231127 < N →
      w736890 p N y' (w140159 κ n i ⊓
          .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + w004386 k s)))
        (w928214 (κ := κ) (φ := φ) (s := s) p n
            (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def w794577 : Prop := w420976 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : v819083 ι s (w300870 ι n s k) → w988133 ι κ φ s → ℤ),
        w797570 p n y' (w193424 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : v129527 (w080701.w702044 p) (fun _ : ι => n))
        (A : v129527 (w080701.w702044 p) (w651953 ι κ φ n s)) (w671894 w231127 : ℝ),
      0 < (i : ℕ) → C ∈ w271546 p _ _ 1 w671894 → A ∈ w271546 p _ _ 1 w231127 → w671894 + w231127 < N →
      ∃ S : Finset (v174850 (fun _ : ι => n)), (∀ J ∈ S, v957260 p 1 J ≤ 2 * w004386 k s * N ∧
          w005523 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w212192 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ w271546 p _ _ 1 w671894 ∧
          ∀ i' : Fin s, i' < i → w005523 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w212192 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              w271546 p _ _ (w502878 (w692926 κ i')) (2 * w004386 k s * N)) ∧
        w736890 p N y' (w140159 κ n i) (w928214 (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, w005523 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w212192 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

def w042320 : Prop :=
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, w928214 (κ := κ) (φ := φ) (s := s) p n
      (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      w271546 p (w651953 ι κ φ n s) (w080701.w702044 p) 1 k) ∧
  ∀ B : v174850 (fun _ : κ => n), w928214 (κ := κ) (φ := φ) (s := s) p n
      (ev (w080701.w702044 p) (fun _ : κ => n)
          (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c)) (monomial B 1)) ∈
    w271546 p (w651953 ι κ φ n s) (w080701.w702044 p) 1 (k * v957260 p 1 B)

end w403962.v823908

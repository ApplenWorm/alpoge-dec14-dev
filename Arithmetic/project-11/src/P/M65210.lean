import P.M71072
import P.M58491

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w895625
open w439130 w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)
open w439130.E

variable [v074912]

def w600693 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], v074912.w623496 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : v129527 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ w271546 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ v074912.w623496 d n M) →
        Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) (w502878 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ w084218 dep K (w664217 p K fun l => eval z (Ξ l)) (w502878 T) θ'

def w966416 : Prop := v823908.w420976 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : v823908.v819083 ι s (v823908.w300870 ι n s k) → v823908.w988133 ι κ φ s → ℤ), (∀ c, (ρ
        c).totalDegree ≤ k) →
    v823908.w797570 p n y' (v823908.w193424 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : v174850
        (fun _ : κ => n)) (A : v129527 (w080701.w702044 p) (v823908.w651953 ι κ φ n s)) (w231127 : ℝ),
      3 * v823908.w004386 k s * N < v957260 p 1 B → A ∈ w271546 p _ _ 1 w231127 → k * v957260 p 1 B + w231127 < N →
      v823908.w736890 p N y' (w140159 κ n i ⊓ v823908.w534803 κ n) (v823908.w928214
          (κ := κ) (φ := φ) (s := s) p n
        (ev (w080701.w702044 p) (fun _ : κ => n) (fun c => aeval (w317477 p (fun _ : ι => n)
            (w080701.w702044 p)) (ρ c))
          (monomial B 1)) * A)

def w819789 : Prop := v823908.w420976 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : v823908.v819083 ι s (v823908.w300870 ι n s k) → v823908.w988133 ι κ φ s → ℤ), (∀ j, j <
        s → ∀ f, (u j f).totalDegree ≤ k) →
    v823908.w797570 p n y' (v823908.w193424 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : v129527 (w080701.w702044 p) (v823908.w651953 ι κ φ n s))
        (w231127 : ℝ),
      0 ≤ gg → (gg + 3 * v823908.w004386 k s) * N < E → A ∈ w271546 p _ _ 1 w231127 → k * (E : ℝ) + w231127 <
          N →
      v823908.w736890 p N y' (w140159 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg
          + v823908.w004386 k s)))
        (v823908.w928214 (κ := κ) (φ := φ) (s := s) p n (w199037 p _ _ (MvPolynomial.map
            (Int.castRingHom _)
            (u i f))) ^ E * A)

def w794577 : Prop := v823908.w420976 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : v823908.v819083 ι s (v823908.w300870 ι n s k) → v823908.w988133 ι κ φ s → ℤ),
    v823908.w797570 p n y' (v823908.w193424 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : v129527 (w080701.w702044 p) (fun _ : ι => n)) (A : v129527 (w080701.w702044 p)
        (v823908.w651953 ι κ φ n s)) (w671894 w231127 : ℝ),
      0 < (i : ℕ) → C ∈ w271546 p _ _ 1 w671894 → A ∈ w271546 p _ _ 1 w231127 → w671894 + w231127 < N →
      ∃ S : Finset (v174850 (fun _ : ι => n)), (∀ J ∈ S, v957260 p 1 J ≤ 2 * v823908.w004386 k s * N ∧
          v823908.w005523 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p)
                (fun _ : ι => n) (v823908.w212192 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ w271546 p _ _ 1 w671894 ∧
          ∀ i' : Fin s, i' < i → v823908.w005523 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p)
              J C) *
            ev (w080701.w702044 p)
                (fun _ : ι => n) (v823908.w212192 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              w271546 p _ _ (w502878 (v823908.w692926 κ i')) (2 * v823908.w004386 k s * N)) ∧
        v823908.w736890 p N y' (w140159 κ n i) (v823908.w928214 (κ := κ) (φ := φ) (s := s)
            p n C * A -
          ∑ J ∈ S, v823908.w005523 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p)
                (fun _ : ι => n) (v823908.w212192 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def w778776 (x : w095908 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + v823908.w929299 k / k ≤ w523261 x l ∧ (w523261 x l : ℝ) ≤ τ l +
      v823908.w929299 k / k + 3 / v074912.sz k) ∧
  (∀ i : Fin s, γ i + 2 * v823908.w929299 k ≤ w862382 x i)

open Classical in
def w706972 (x : w095908 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, v823908.w051713 k s (i + 1) (w862382 x i) + v823908.w749975 k s (i + 1) *
      v823908.w929299 k ≤
      ∑ f ∈ Finset.univ.filter
          (fun f => x.2.2.2 i f = true), dq i f * v823908.w770292 k s (i + 1)
          (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * v823908.w770292 k s (i + 1) (x.2.2.1 i f) ≤ v823908.w749975 k s (i + 1) *
          (k : ℝ) ^ 2 / 3)
end

def w101307 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      w949130 ι κ φ n s k →
  k < v074912.sz k ∧ ∀ x : w095908 ι φ s k, (w462499 ι κ φ n s k x).v855993

def w492506 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (w371900 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧
      τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ w371900 j f ∧ w371900 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * w371900 j f) →
    ∃ x : w095908 ι φ s k, w778776 x g τ γ ∧ w706972 x (fun i f => w371900 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (v074912.sz k : ℝ) ≤ w371900 i f)

def w075097 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      w949130 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : w095908 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : v823908.v819083 ι s (v823908.w300870 ι n s k) → v823908.w988133 ι κ φ s → ℤ),
    w778776 x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p → v823908.w797570 p n y'
        (v823908.w193424 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (v823908.w001238 k s (i + 1) N) → v129527 (w080701.w702044 p)
        (fun _ : ι => n)),
      (∀ a, P a ∈ v823908.w658734 p n k
          (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c)) τ γ
          (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : v129527 (w080701.w702044 p) (v823908.w651953 ι κ φ n s), R ∈ w271546 p _ _ (w502878
          (v823908.w692926 κ i)) (v823908.w936705 k s
          (i + 1) * N) →
        R ∈ w271546 p _ _ 1 (v823908.w273444 k s (i + 1) * N) →
        ∃ h : (∏ a, v823908.w928214 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ w722469 p
            (v823908.w651953 ι κ φ n s)
            (w080701.w702044 p) N,
          (⟨_, h⟩ : w722469 p (v823908.w651953 ι κ φ n s) (w080701.w702044 p) N) ∈ w465421 p
              (v823908.w651953 ι κ φ n s) N y'
              (w988748 κ n x i)

def w066917 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : w095908 ι φ s k) (p : ℕ) [Fact p.Prime]
      (N : ℝ),
    w778776 x g τ γ → (v074912.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → v129527 (w080701.w702044 p)
        (fun _ : ι => n)),
    (m : ℝ) ≤ v823908.w749975 k s (i + 1) * N → (∀ a, P a ∈ w271546 p _ _ 1 k ⊓ w271546 p _ _ τ (γ i)) →
    ∀ R : v129527 (w080701.w702044 p) (v823908.w651953 ι κ φ n s), R ∈ w271546 p _ _ (w502878
        (v823908.w692926 κ i)) (v823908.w936705 k s
        (i + 1) * N) →
      (∏ a, v823908.w928214 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        w240864 p (v823908.w651953 ι κ φ n s) (w080701.w702044 p)
                (fun l => (w479210 κ x i l : ℝ)) (v823908.w051713 k s
                (i + 1) (w862382 x i) * N)

def w579666 : Prop := v823908.w420976 → w066917 →
    v823908.w042320 → w966416 →
    w819789 → w794577 → w075097

def w414963 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : w095908 ι φ s k), 1 ≤ k →
  ∀ l, (w462499 ι κ φ n s k x).τ l ≤ 1

def w528266 : Prop := v823908.w300359 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      w949130 ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : w095908 ι φ s k),
    (((Q + 1) * v074912.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ v023688 (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * v074912.sz k : ℕ) : ℝ) * (v023688
        (y l) - e l * Real.log q) ≤ J) →
    (∀ i, v665907 k ((Q + 1) * v074912.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
        w778776 x g τ γ →
    w077423 (w462499 ι κ φ n s k x) Q J q (w980814.w061883 (s := s) (k := k) n y w
        ρ pl) (w980814.w479237 (s := s) (k :=
        k) n e pl)

end w403962.w895625

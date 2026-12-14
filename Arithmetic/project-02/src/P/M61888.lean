import P.M20063
import P.M54061

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)
open w439130.E w439130.E.w735106

variable [v074912]

def w171972 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], v074912.w623496 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : v129527 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ w271546 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ v074912.w623496 d n M) →
        Q ∈ w084218 dep K (w664217 p K fun l => eval ω (Ξ l)) (w502878 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ w084218 dep K (w664217 p K fun l => eval z (Ξ l)) (w502878 T) θ'

def w129761 : Prop := w335713 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : v174850 (fun _ : κ => n)) (A : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) (w231127 : ℝ),
      3 * w864701 k s * N < v957260 p 1 B → A ∈ w271546 p _ _ 1 w231127 → k * v957260 p 1 B + w231127 < N →
      w509259 p N y' (w915440 κ n i ⊓ w493302 κ n) (v602423 (κ := κ) (φ := φ) (s := s) p n
        (ev (w080701.w702044 p) (fun _ : κ => n) (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c))
          (monomial B 1)) * A)

def w366746 : Prop := w335713 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) (w231127 : ℝ),
      0 ≤ gg → (gg + 3 * w864701 k s) * N < E → A ∈ w271546 p _ _ 1 w231127 → k * (E : ℝ) + w231127 < N →
      w509259 p N y' (w915440 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + w864701 k s)))
        (v602423 (κ := κ) (φ := φ) (s := s) p n (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def w988078 : Prop := w335713 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ),
    w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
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
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * w136913 k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * w136913 k s (i + 1) (x.2.2.1 i f) ≤ w591178 k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def w787071 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → w885911 ι κ φ n s k →
  k < v074912.sz k ∧ ∀ x : v167553 ι φ s k, (w834666 ι κ φ n s k x).v855993

def w928867 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (w371900 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ w371900 j f ∧ w371900 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * w371900 j f) →
    ∃ x : v167553 ι φ s k, w313708 x g τ γ ∧ w551207 x (fun i f => w371900 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (v074912.sz k : ℝ) ≤ w371900 i f)

def w600746 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → w885911 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ),
    w313708 x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p → w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (w922812 k s (i + 1) N) → v129527 (w080701.w702044 p) (fun _ : ι => n)),
      (∀ a, P a ∈ w707803 p n k (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c)) τ γ
          (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : v129527 (w080701.w702044 p) (w198376 ι κ φ n s), R ∈ w271546 p _ _ (w502878 (w591434 κ i)) (w762717 k s (i + 1) * N) →
        R ∈ w271546 p _ _ 1 (w197929 k s (i + 1) * N) →
        ∃ h : (∏ a, v602423 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ w722469 p (w198376 ι κ φ n s) (w080701.w702044 p) N,
          (⟨_, h⟩ : w722469 p (w198376 ι κ φ n s) (w080701.w702044 p) N) ∈ w465421 p (w198376 ι κ φ n s) N y' (w120647 κ n x i)

def w978397 : Prop := v739701 → w335713 → w171972 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → w885911 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : v167553 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ) (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p → w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → w551207 x dq →
    (w834666 ι κ φ n s k x).w828347 p N y' dp →
    ∀ i : Fin s, w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w120647 κ n x i) ≤ w769371 k s i / v074912.sz k

def w839217 : Prop := v739701 → w713533 → w335713 → w171972 → w600746 → w978397 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → w885911 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ) (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p → w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → w551207 x dq →
    (w834666 ι κ φ n s k x).w828347 p N y' dp →
    w313708 x g τ γ → w071004 n s k p z ρ u g τ γ

def w933089 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    w313708 x g τ γ → (v074912.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → v129527 (w080701.w702044 p) (fun _ : ι => n)),
    (m : ℝ) ≤ w591178 k s (i + 1) * N → (∀ a, P a ∈ w271546 p _ _ 1 k ⊓ w271546 p _ _ τ (γ i)) →
    ∀ R : v129527 (w080701.w702044 p) (w198376 ι κ φ n s), R ∈ w271546 p _ _ (w502878 (w591434 κ i)) (w762717 k s (i + 1) * N) →
      (∏ a, v602423 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        w240864 p (w198376 ι κ φ n s) (w080701.w702044 p) (fun l => (w980071 κ x i l : ℝ)) (w148637 k s (i + 1) (w528054 x i) * N)

def w501882 : Prop := w335713 → w933089 → w270486 → w129761 → w366746 → w988078 → w600746

def w101724 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : v167553 ι φ s k), 1 ≤ k →
  ∀ l, (w834666 ι κ φ n s k x).τ l ≤ 1

def w593562 : Prop := w624679 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → w885911 ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : v167553 ι φ s k),
    (((Q + 1) * v074912.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ v023688 (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * v074912.sz k : ℕ) : ℝ) * (v023688 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, v665907 k ((Q + 1) * v074912.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → w313708 x g τ γ →
    w077423 (w834666 ι κ φ n s k x) Q J q (w565859 (s := s) (k := k) n y w ρ pl) (w339329 (s := s) (k := k) n e pl)

end w439130.w949381.w391179

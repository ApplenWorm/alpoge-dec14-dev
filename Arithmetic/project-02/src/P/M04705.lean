import P.M02618
import P.M35785
import P.M61888

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448 v896959
open w357961.w560388 (w689164 w850890)

variable [v074912]

def w747698 : Prop := w609834 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : v174850 (fun _ : κ => n)) (A : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) (w231127 : ℝ),
      3 * w864701 k s * N < v957260 p 1 B → A ∈ w271546 p _ _ 1 w231127 → k * v957260 p 1 B + w231127 < N →
      w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w915440 κ n i ⊓ w493302 κ n)
        (v602423 (κ := κ) (φ := Unit) (s := s) p n
          (ev (w080701.w702044 p) (fun _ : κ => n) (w345619 p n ρ) (monomial B 1)) * A)

def w072739 : Prop := w609834 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) (w231127 : ℝ),
      0 ≤ gg → (gg + 3 * w864701 k s) * N < E → A ∈ w271546 p _ _ 1 w231127 → k * (E : ℝ) + w231127 < N →
      w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)
        (w915440 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + w864701 k s)))
        (v602423 (κ := κ) (φ := Unit) (s := s) p n (w199037 p _ _ (X (pl i))) ^ E * A)

def w635607 : Prop := w609834 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (N : ℝ),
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


def w292731 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → w885911 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι Unit s k) (N : ℝ),
    w313708 x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (w922812 k s (i + 1) N) → v129527 (w080701.w702044 p) (fun _ : ι => n)),
      (∀ a, P a ∈ w707803 p n k (w345619 p n ρ) τ γ (fun j (_ : Unit) => w199037 p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s), R ∈ w271546 p _ _ (w502878 (w591434 κ i)) (w762717 k s (i + 1) * N) →
        R ∈ w271546 p _ _ 1 (w197929 k s (i + 1) * N) →
        w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w120647 κ n x i)
          ((∏ a, v602423 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def w369062 : Prop := w609834 → w933089 → w599863 → w747698 → w072739 → w635607 → w292731

def w205401 : Prop := w852828 → w609834 → w293600 v074912.w623496 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → w885911 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (x : v167553 ι Unit s k) (N : ℝ) (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → w551207 x dq →
    E.w017769 (w834666 ι κ Unit n s k x) (w957111 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)) dp (1 / (v074912.sz k : ℝ)) →
    ∀ i : Fin s, w957111 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w922546 κ n i) (w120647 κ n x i) ≤ w769371 k s i / v074912.sz k

def w747823 : Prop := w852828 → w777653 → w609834 → w293600 v074912.w623496 → w292731 → w205401 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → w885911 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι Unit s k) (N : ℝ)
    (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → w551207 x dq →
    E.w017769 (w834666 ι κ Unit n s k x) (w957111 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)) dp (1 / (v074912.sz k : ℝ)) →
    w313708 x (fun j _ => g j) τ γ → w546075 p n s k z ρ pl g τ γ

def w274995 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : v167553 ι Unit s k),
  w184612 (w834666 ι κ Unit n s k x)

def w253373 : Prop := w631810 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → w885911 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : v167553 ι Unit s k),
    (((Q + 1) * v074912.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ w370835 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * v074912.sz k : ℕ) : ℝ) * (w168457 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, w837088 k ((Q + 1) * v074912.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → w313708 x (fun j _ => g j) τ γ →
    w639301 (w834666 ι κ Unit n s k x) Q J q M (w825281 (s := s) (k := k) n y ρ pl)
      (w180196 (s := s) (k := k) n e pl)

end w439130.w949381.w391179.Over

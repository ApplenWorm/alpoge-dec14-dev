import P.M49103
import P.M16726
import P.M38318
import P.M35376

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def w313708 (x : v167553 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + w164545 k / k ≤ w754010 x l ∧ (w754010 x l : ℝ) ≤ τ l + w164545 k / k + 3 / w468242 k) ∧
  (∀ i : Fin s, γ i + 2 * w164545 k ≤ w528054 x i)

open Classical in
def w551207 (x : v167553 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, w148637 k s (i + 1) (w528054 x i) + w591178 k s (i + 1) * w164545 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * w136913 k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * w136913 k s (i + 1) (x.2.2.1 i f) ≤ w591178 k s (i + 1) * (k : ℝ) ^ 2 / 3)

def w323743 (x : v167553 ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop :=
  w313708 x g τ γ ∧ w551207 x (fun i f => v023688 (eval z (u i f)) / J)

def w217070 (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def w707803 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n) (j : ℕ) : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  w271546 p _ _ 1 k ⊓ w271546 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ w783971 p _ n k r ⊔ null p _ n k r τ γ U j) * w271546 p _ _ 1 k
end

def w832637 : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  w769371 k s s / w468242 k < (w864701 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < w864701 k s ∧ 2 ≤ w864701 k s * w468242 k ∧
  w197929 k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → w889255 d n k s < w468242 k ∧
    (k + 1 : ℝ) * Real.log ((w889255 d n k s + 2) * (k + 1)) + 2 ≤ w164545 k / k * w468242 k ∧
    (k + 2) ^ (2 * k + 2) * ((w889255 d n k s + 2) ^ k + 8) ≤ w468242 k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ w468242 k ∧
  (k : ℝ) * Real.log (w468242 k) + k * Real.log (k + 1) + 2 ≤ w468242 k / (12 * (k : ℝ) ^ 3)

def w787071 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < w468242 k ∧ ∀ x : v167553 ι φ s k, (w834666 ι κ φ n s k x).v855993

def w928867 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (w371900 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ w371900 j f ∧ w371900 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * w371900 j f) →
    ∃ x : v167553 ι φ s k, w313708 x g τ γ ∧ w551207 x (fun i f => w371900 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (w468242 k : ℝ) ≤ w371900 i f)

def w624679 : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → v665907 k Q J F →
  v023688 (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def w488056 : Prop := w624679 → w832637 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι φ s k), (((Q + 1) * w468242 k : ℕ) : ℝ) ≤ J →
    w776062 s k ((Q + 1) * w468242 k) J z ρ u g τ γ → w313708 x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (w468242 k : ℝ) ≤ v023688 (eval z (u i f)) / J) →
    (w834666 ι κ φ n s k x).Val Q J (w491099 (s := s) (k := k) n z ρ u)

def w176993 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * w468242 k : ℕ) : ℝ) ≤ J → w776062 s k ((Q + 1) * w468242 k) J z ρ u g τ γ →
    ∃ x : v167553 ι φ s k, (w834666 ι κ φ n s k x).Val Q J (w491099 (s := s) (k := k) n z ρ u) ∧ w323743 x J z u g τ γ

def w600746 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ),
    w313708 x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    w468242 k < p → (w468242 k : ℝ) ≤ N → N ^ 3 ≤ p → w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (w922812 k s (i + 1) N) → v129527 (w080701.w702044 p) (fun _ : ι => n)),
      (∀ a, P a ∈ w707803 p n k (fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c)) τ γ
          (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : v129527 (w080701.w702044 p) (w198376 ι κ φ n s), R ∈ w271546 p _ _ (w502878 (w591434 κ i)) (w762717 k s (i + 1) * N) →
        R ∈ w271546 p _ _ 1 (w197929 k s (i + 1) * N) →
        ∃ h : (∏ a, v602423 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ w722469 p (w198376 ι κ φ n s) (w080701.w702044 p) N,
          (⟨_, h⟩ : w722469 p (w198376 ι κ φ n s) (w080701.w702044 p) N) ∈ w465421 p (w198376 ι κ φ n s) N y' (w120647 κ n x i)

def w978397 : Prop := v739701 → w335713 → w171972 → w832637 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : v167553 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ) (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    w468242 k < p → (w468242 k : ℝ) ≤ N → N ^ 3 ≤ p → w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → w551207 x dq →
    (w834666 ι κ φ n s k x).w828347 p N y' dp →
    ∀ i : Fin s, w726233 p (w198376 ι κ φ n s) N y' (w922546 κ n i) (w120647 κ n x i) ≤ w769371 k s i / w468242 k

def w839217 : Prop := v739701 → w713533 → w335713 → w171972 → w600746 → w978397 → w832637 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ) (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    w468242 k < p → (w468242 k : ℝ) ≤ N → N ^ 3 ≤ p → w217070 p n y' (w491099 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → w551207 x dq →
    (w834666 ι κ φ n s k x).w828347 p N y' dp →
    w313708 x g τ γ → w071004 n s k p z ρ u g τ γ

end w439130.w949381

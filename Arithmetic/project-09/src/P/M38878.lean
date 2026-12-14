import P.M33215

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def w713174 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (v129527 K (fun _ : w056039 ι φ s => n)) :=
  restrictSupport K {a | w544844 p n k τ a ≤ N}
def w067364 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (v129527 K (fun _ : w056039 ι φ s => n)) :=
  restrictSupport K {a | w544844 p n k τ a = N}
open Classical in
def w754557 (n : ℕ) (hn : 0 < n) : v129527 K (fun _ : w056039 ι φ s => n) →ₐ[K] v129527 K (fun _ : w056039 ι φ s => n) :=
  aeval fun v => if v = v356603 n hn then 1 else X v
def w077719 : w056039 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def w858058 (n : ℕ) (hn : 0 < n) : v129527 K (fun _ : w056039 ι φ s => n) := X (v356603 n hn) ^ p ^ (n - 1)
def w768393 (n : ℕ) : w300491 p (w056039 ι φ s) (v129527 K (fun _ : w056039 ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + w714695 p K n
  | l => w317477 p (fun _ : w056039 ι φ s => n) K l
end

def w438915 (n k : ℕ) : ℕ := 3 * w582906 n k * k ^ 3

def w737806 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : v129527 K (fun _ : w056039 ι φ s => n)),
  (F ∈ w713174 p K n k τ N → G ∈ w713174 p K n k τ N' → w904492 p K n k hn τ (N + N') (F * G) = w904492 p K n k hn τ N F * w904492 p K n k hn τ N' G) ∧
  w904492 (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (v356603 n hn) ^ N' ∧
  w904492 p K n k hn τ N (F + G) = w904492 p K n k hn τ N F + w904492 p K n k hn τ N G ∧
  (∀ c : K, w904492 p K n k hn τ N (c • F) = c • w904492 p K n k hn τ N F) ∧
  (F ∈ w713174 p K n k τ N → w904492 p K n k hn τ N F ∈ w067364 p K n k τ N) ∧
  (∀ d : ℝ, F ∈ w271546 p _ K 1 d → w904492 p K n k hn τ N F ∈ w271546 p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ w271546 p _ K (w077719 (ι := ι) (φ := φ) (s := s)) d → w904492 p K n k hn τ N F ∈ w271546 p _ K w077719 d) ∧
  (∀ E : ℕ, F ∈ w271546 p _ K (w183838 n k τ) E ↔ F ∈ w713174 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ w067364 p K n k τ N → w904492 p K n k hn τ N (w754557 K n hn G) = G)

def w811319 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : v129527 K (fun _ : ι => n)),
  w049056 (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (v356603 n hn) = 0} ∧
  w049056 (s := s) (φ := φ) p K n k τ P ∈ w271546 p _ K w077719 0 ∧
  (∀ d e : ℝ, P ∈ w271546 p _ K 1 d → P ∈ w271546 p _ K (fun l => (w927159 n k τ l : ℝ)) e →
    w049056 (s := s) (φ := φ) p K n k τ P ∈ w271546 p _ K (w183838 n k τ) (e + (n - 1) * d) ∧
    w049056 (s := s) (φ := φ) p K n k τ P ∈ w271546 p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, w049056 (s := s) (φ := φ) p K n k τ (w199037 p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    w199037 p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → w056039 ι φ s) U))

def w299121 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (WittVector.map (w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ).toRingHom (w465968 p n ρ i)).coeff j =
    (w892533 p (w080701.w702044 p) n (w110935 (w927159 n k τ) (ρ i)) *
      aeval (w768393 p (w080701.w702044 p) n) (hom (s := s) (w927159 n k τ) (w110935 (w927159 n k τ) (ρ i)) (ρ i))).coeff j ∧
  w754557 (w080701.w702044 p) n hn ((w307856 (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
    (aeval (w768393 p (w080701.w702044 p) n) (hom (s := s) (w927159 n k τ) (w110935 (w927159 n k τ) (ρ i)) (ρ i))).coeff j

def w751055 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (w307856 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈ w067364 p (w080701.w702044 p) n k τ (w110935 (w927159 n k τ) (ρ i) * p ^ j)

def w776283 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ c ∈ w783971 p (w080701.w702044 p) n k (w465968 p n ρ), ∀ A ∈ w271546 p _ (w080701.w702044 p) 1 k,
    w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ (c * A) ∈ w271546 p _ (w080701.w702044 p) (w183838 n k τ) (w438915 n k) ∧
    v931748 p (w080701.w702044 p) n k hn τ (w438915 n k) (w049056 (s := s) p (w080701.w702044 p) n k τ (c * A)) ∈
      w783971 p (w080701.w702044 p) n (w093005 k) (w307856 (s := s) p n k τ ρ u) * w271546 p _ (w080701.w702044 p) 1 (2 * (w438915 n k : ℝ))

def w161995 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (w219224 : ℕ), ∀ j < n,
  (w892533 (ι := ι) (φ := φ) (s := s) p K n w219224).coeff j ∈ w713174 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : v174850 (fun _ : w056039 ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = w568198 ∧ 0 < v.1.2}

def w482709 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support, ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def w268350 : Prop := w737806 → w811319 → w161995 → w482709 → w299121 → w751055 → w776283

def w819699 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ w271546 p _ (w080701.w702044 p) 1 k,
    w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ (w951190 p n u g j f * A) ∈
      w271546 p _ (w080701.w702044 p) (w183838 n k τ) (w438915 n k) ∧
    v931748 p (w080701.w702044 p) n k hn τ (w438915 n k) (w049056 (s := s) p (w080701.w702044 p) n k τ (w951190 p n u g j f * A)) ∈
      (Submodule.span _ {w179036 (s := s) p n g j f} ⊔ w783971 p (w080701.w702044 p) n (w093005 k) (w307856 (s := s) p n k τ ρ u)) *
        w271546 p _ (w080701.w702044 p) 1 (2 * (w438915 n k : ℝ))

def w861151 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : v129527 (w080701.w702044 p) (fun _ : w056039 ι φ s => n),
    α ∈ w271546 p _ _ 1 (2 * (a + G)) ∧ β ∈ w271546 p _ _ 1 (2 * (a + G)) ∧ γ ∈ w271546 p _ _ 1 (2 * (a + G)) ∧
    1 = w858058 p _ n hn ^ a * α + w199037 p _ _ (X (w147868 j f 0)) ^ G * β +
      ((w307856 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def w054608 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), 0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : w844196 κ φ s),
  ((w307856 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      w199037 p _ (w080701.w702044 p) (MvPolynomial.map (Int.castRingHom _) (w913770 n k τ ρ u i)) ∧
    ((w307856 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ w783971 p (w080701.w702044 p) n (w093005 k) (w307856 (s := s) p n k τ ρ u)

def w182755 : Prop := w737806 → w811319 → w054608 → w819699

def w798395 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card φ ≤ k → 0 < n → n ≤ k →
  ∀ (w993658 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → w949381.w776062 s k w993658 J z ρ u g τ γ →
  (∀ l, 0 ≤ τ l ∧ (w927159 n k τ l : ℝ) ≤ w582906 n k * τ l + 1 ∧ w927159 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (w582906 n k : ℝ) * γ i + n * k ≤ w665140 n k γ i ∧
    n * k + w665140 n k γ i ≤ w438915 n k ∧ w029735 n k * w665140 n k γ i ≤ w451514 k γ i) ∧
  4 * w438915 n k + 2 * k ≤ w093005 k

def w963065 : Prop := w737806 → w811319 → w776283 → w819699 → w861151 → w054608 → w798395 → w328275

end w439130.E.w735106

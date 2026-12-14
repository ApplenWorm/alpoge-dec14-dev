import P.M51124
import P.M89925

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def w183838 (n k : ℕ) (τ : ι → ℝ) : w056039 ι φ s → ℝ
  | Sum.inl l => w927159 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def v356603 (n : ℕ) (hn : 0 < n) : v973332 (fun _ : w056039 ι φ s => n) := ⟨(w568198, 0), hn⟩

def w562748 (n k : ℕ) (τ : ι → ℝ) : w056039 ι φ s → ℕ
  | Sum.inl l => w927159 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def w544844 (n k : ℕ) (τ : ι → ℝ) (a : v174850 (fun _ : w056039 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : v973332 (fun _ : w056039 ι φ s => n) => w562748 n k τ v.1.1 * p ^ v.1.2) a

def w904492 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : v129527 K (fun _ : w056039 ι φ s => n)) : v129527 K (fun _ : w056039 ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) (F.coeff a)

def v931748 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : v129527 K (fun _ : w056039 ι φ s => n)) : v129527 K (fun _ : w056039 ι φ s => n) :=
  w904492 p K n k hn τ (p ^ (n - 1) * E) F

def w714695 (n : ℕ) : WittVector p (v129527 K (fun _ : w056039 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(w568198, j), h.2⟩ else 0

def w892533 (n w219224 : ℕ) : WittVector p (v129527 K (fun _ : w056039 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((w219224 + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * w714695 (ι := ι) (φ := φ) (s := s) p K n ^ i

def w049056 (n k : ℕ) (τ : ι → ℝ) : v129527 K (fun _ : ι => n) →ₐ[K] v129527 K (fun _ : w056039 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l) * w892533 p K n (w927159 n k τ l))

def w665140 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(w582906 n k : ℝ) * γ j⌉₊ + n * k

def w465968 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  fun i => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)
def w951190 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n :=
  fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def w307856 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    w300491 p (w844196 κ φ s) (v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n) :=
  fun i => aeval (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p)) (w913770 n k τ ρ u i)
def w179036 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n :=
  fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (w024830 s j f))) ^ g j f
end

def w328275 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
  ∀ (w993658 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → w949381.w776062 s k w993658 J z ρ u g τ γ →
  ∀ (p : ℕ) [Fact p.Prime], ∀ i < s,
  ∀ P ∈ w949381.w707803 p n k (w465968 p n ρ) τ γ (w951190 p n u g) i,
    w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ P ∈ w271546 p _ (w080701.w702044 p) (w183838 (s := s) n k τ) (w665140 n k γ i) ∧
    v931748 (s := s) p (w080701.w702044 p) n k hn τ (w665140 n k γ i) (w049056 (s := s) p (w080701.w702044 p) n k τ P) ∈
      null p (w080701.w702044 p) n (w093005 k) (w307856 (s := s) p n k τ ρ u) (w232697 (s := s) n k τ u) (w451514 k γ) (w179036 (s := s) p n g) (i + 1)

def w815561 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
  (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) (q p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
  ∀ (E : ℕ) (P : v129527 (w080701.w702044 p) (fun _ : ι => n)),
    w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ P ∈ w271546 p _ (w080701.w702044 p) (w183838 (s := s) n k τ) E →
  ∀ z' : w056039 ι φ s → ℤ, w093809 q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
    ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z') (v931748 (s := s) p (w080701.w702044 p) n k hn τ E (w049056 (s := s) p (w080701.w702044 p) n k τ P)) = 0 →
    ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P = 0

def w959861 : Prop := w328275 → w815561 → w158038

end w439130.E.w735106

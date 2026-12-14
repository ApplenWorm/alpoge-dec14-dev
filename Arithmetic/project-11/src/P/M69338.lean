import P.M44798

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def w629505 (n k : ℕ) (τ : ι → ℝ) : w443265 ι φ s → ℝ
  | Sum.inl l => w445442 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def w727109 (n : ℕ) (hn : 0 < n) : v973332 (fun _ : w443265 ι φ s => n) := ⟨(w189267, 0), hn⟩

def w931646 (n k : ℕ) (τ : ι → ℝ) : w443265 ι φ s → ℕ
  | Sum.inl l => w445442 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def w223043 (n k : ℕ) (τ : ι → ℝ) (a : v174850 (fun _ : w443265 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : v973332 (fun _ : w443265 ι φ s => n) =>
    w931646 n k τ v.1.1 * p ^ v.1.2) a

def w746791 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : v129527 K (fun _ : w443265 ι φ s => n)) : v129527 K (fun _ : w443265 ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a + Finsupp.single (w727109 n hn) (N - w223043 p n k τ a)) (F.coeff a)

def w460771 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ)
    (F : v129527 K (fun _ : w443265 ι φ s => n)) : v129527 K (fun _ : w443265 ι φ s => n) :=
  w746791 p K n k hn τ (p ^ (n - 1) * E) F

def w385398 (n : ℕ) : WittVector p (v129527 K (fun _ : w443265 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(w189267, j), h.2⟩ else 0

def w658790 (n m : ℕ) : WittVector p (v129527 K (fun _ : w443265 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : WittVector p _) *
    w385398 (ι := ι) (φ := φ) (s := s) p K n ^ i

def w824519 (n k : ℕ) (τ : ι → ℝ) :
    v129527 K (fun _ : ι => n) →ₐ[K] v129527 K (fun _ : w443265 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l =>
    w317477 p (fun _ : w443265 ι φ s => n) K (Sum.inl l) *
      w658790 p K n (w445442 n k τ l))

def w076313 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(w283026 n k : ℝ) * γ j⌉₊ + n * k

def w630725 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) :
    w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  fun i => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)

def w848890 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) :
    ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n :=
  fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f

def w362266 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) :
    w300491 p (w866719 κ φ s) (v129527 (w080701.w702044 p) fun _ : w443265 ι φ s => n) :=
  fun i => aeval (w317477 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p))
    (w290052 n k τ ρ u i)

def w305621 (n : ℕ) (g : ℕ → φ → ℕ) :
    ℕ → φ → v129527 (w080701.w702044 p) fun _ : w443265 ι φ s => n :=
  fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (w495231 s j f))) ^ g j f

end

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def w603586 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (v129527 K (fun _ : w443265 ι φ s => n)) :=
  restrictSupport K {a | w223043 p n k τ a ≤ N}

def w128963 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (v129527 K (fun _ : w443265 ι φ s => n)) :=
  restrictSupport K {a | w223043 p n k τ a = N}

open Classical in
def w295700 (n : ℕ) (hn : 0 < n) :
    v129527 K (fun _ : w443265 ι φ s => n) →ₐ[K] v129527 K (fun _ : w443265 ι φ s => n) :=
  aeval fun v => if v = w727109 n hn then 1 else X v

def w404526 : w443265 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

def w860427 (n : ℕ) (hn : 0 < n) : v129527 K (fun _ : w443265 ι φ s => n) :=
  X (w727109 n hn) ^ p ^ (n - 1)

def w832543 (n : ℕ) : w300491 p (w443265 ι φ s) (v129527 K (fun _ : w443265 ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + w385398 p K n
  | l => w317477 p (fun _ : w443265 ι φ s => n) K l

end

def w108639 (n k : ℕ) : ℕ := 3 * w283026 n k * k ^ 3

end w403962.w089526

module
public import P.M89109
public import P.M58801

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def w229949 (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def w988884 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff 0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def w944449 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S), ∀ j < n,
    (y * w229949 p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

def w268085 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) (m n : ℕ) (l : ι), ∀ j ≤ m,
    (w229949 p n (w317477 p (fun _ : ι => m + 1) K l)).coeff j ∈
      w548977 p (fun _ : ι => m + 1) K 1 ((n - 1 : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1))

def w551268 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r → ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p (u.coeff 0) ^ (r - m) * w988884 p r m u).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def w223327 (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    w300491 p (Fin N) (v129527 K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* v129527 K fun _ : ι => m + 1) (a b) * w317477 p (fun _ : ι => m + 1) K (y b i)

def w700534 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (w539149 j i)) : MvPolynomial ι K))
end Bin

def w420466 (m w878712 : ℕ) : ℕ := (2 * w878712 + 2) ^ 4 ^ m + (m + 1) * w878712
def w145086 (N m w878712 : ℕ) : ℕ := 4 * N * (m + 1) * (w420466 m w878712 + w878712 + 1)

def w282182 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N m w878712 : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → w420466 m w878712 < p →
  ∀ (P₀ : v129527 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ w548977 p (fun _ : Fin N => m + 1) K 1 γ → γ ≤ w878712 →
  ∀ (w768082 : Submodule K (v129527 K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : v174850 fun _ : Fin N => m + 1), v957260 p 1 I ≤ 4 * m →
      ev K (fun _ : Fin N => m + 1) (w223327 p K m N y a) (D p K I P₀) ∈ w768082) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ w420466 m w878712 ∧
      w199037 p (fun _ : ι => m + 1) K (aeval ![w700534 K y j₁, w700534 K y j₂] h) ∈
        w768082 * w271546 p (fun _ : ι => m + 1) K 1 (w145086 N m w878712)

end w439130.v447140.v804606

import P.M86354
import P.M28137
import Q.M32042
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def w279867 {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : WittVector p (v129527 K fun _
    : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => w317477 p (fun _ : ι => m + 1) K (y
      b (w539149 j i)))

def w776332 (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (v129527 K fun _ : ι => m + 1))) :
    w300491 p (Fin N) (MvPolynomial σ (v129527 K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : v129527 K (fun _ : ι => m + 1) →+* _) (w317477 p (fun _ : ι => m +
      1) K (y b i))
end Defs

section Two
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

def w235108 (v : v973332 fun _ : Fin 2 => m + 1) : v973332 fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩

variable (p : ℕ)

def w476266 (v : v973332 fun _ : Fin N => m + 1) : ℕ := if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2

def w516728 (a : v174850 fun _ : Fin N => m + 1) : ℕ := Finsupp.weight (w476266 m j₁ j₂ p) a

variable (K : Type) [Field K]

def w795895 :
    v129527 K (fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 K fun _ : Fin
              2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩) else if v.1.1 = j₂ then C (X ⟨(1,
      v.1.2), v.2⟩) else X v

def w808983 (b : v174850 fun _ : Fin N => m + 1) (P : v129527 K fun _ : Fin N => m +
    1) : v129527 K fun _ : Fin 2 => m + 1 :=
  (w795895 m j₁ j₂ K P).coeff b
end Two

def w168927 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (Q : v129527 K fun _ : Fin N => m + 1) (γ : ℝ) (w768082 : Submodule K (v129527 K
        fun _ : ι => m + 1)),
    Q ∈ w271546 p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (w223327 p K m N y a) Q ∈
        w768082) →
  ∀ (σ : Type) (c : ℕ) (a : Fin (N - 1) → WittVector p (MvPolynomial σ (v129527 K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (ev K (fun _ : Fin N => m + 1) (w776332 p K σ m N y a) Q).coeff β ∈
    w768082 * w271546 p (fun _ : ι => m + 1) K 1 (c * γ)

def w460365 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι), 2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y
        x.1 x.2) →
    (∀ l, w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (w317477 p (fun _ : ι => m
        + 1) K l)) ∧
    (∀ j, w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (w279867 p K m y j)) ∧
    (∀ j, w199037 p (fun _ : ι => m + 1) K (w700534 K y j) = ((w279867 p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (v129527 K fun _ : ι => m + 1),
      (∀ b, w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c
          b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * w317477 p (fun _ : ι => m + 1) K (y b i) = if i = j then w279867 p K
          m y j₁ else 0) ∧
      (∑ b, c b * w317477 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(w279867 p K m y j).coeff 0

def w992931 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m :
      ℕ) (j₁ j₂ : Fin N),
    j₁ ≠ j₂ → ∀ (P : v129527 K fun _ : Fin N => m + 1) (b : v174850 fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, w516728 m j₁ j₂ p b ≤ w516728 m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S) (z : w300491 p (Fin N) (MvPolynomial (v973332 fun _ : Fin N => m +
      1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : v973332 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : v174850 fun _ : Fin 2 => m + 1,
    (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (w235108 m j₁ j₂) I)
        P)).coeff b =
      t ^ ((m + 1) * w516728 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (D p K I
          (w808983 m j₁ j₂ K b P))


def w687895 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : v129527 K fun _ : Fin N => m + 1,
    (∀ (b : v174850 fun _ : Fin N => m + 1) (γ : ℝ), (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ w548977 p (fun _ : Fin N => m + 1) K 1 γ →
      w808983 m j₁ j₂ K b P ∈
        w548977 p (fun _ : Fin 2 => m + 1) K 1 (γ - (w516728 m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m +
                1))) ∧
    (P ≠ 0 → ∃ b : v174850 fun _ : Fin N => m + 1, (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, w516728 m j₁ j₂ p b ≤ w516728 m j₁ j₂ p
          a) ∧ w808983 m j₁ j₂ K b P ≠ 0)

end w403962.w560503

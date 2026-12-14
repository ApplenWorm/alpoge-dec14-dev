module
public import P.M84298

@[expose] public section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

def w490031 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (I : v174850 (w158898 2 (m + 1))),
    P ∈ w922033 p K m θ r l T s → 2 * (m + 1) * v957260 p 1 I ≤ T → D p K I P ∈ w922033 p K m θ r l T (s + 1)

def w204510 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : v129527 K (w158898 2 (m + 1))), P ∈ w922033 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : v129527 K (w158898 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ w922033 p K m θ r l T s ∧ P₁ ∈ w548977 p _ K 1 γ

def w874774 : Prop :=
  ∀ q s m l κ : ℕ, w647950 q s m l → w311432 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    w149250 q (s + 1) l m κ

end w439130.w000119.v692232

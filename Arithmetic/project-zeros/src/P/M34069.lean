module

public import P.M51188

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

open Classical

def v407895 (r i : ℕ) : w189047 := fun j _ => Real.toNNReal (1 - ((i : ℝ) + j) / r)

def w929785 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : w189047 := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then v407895 r i j k
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

def w314079 (η β : ℝ) (k : ℤ) : Prop :=
  7 / 5 * (1 - β) < Real.exp ((k + 1) * η) ∧ Real.exp (k * η) < 7 / 5 * (1 + β)

def w864605 (η : ℝ) (k : ℤ) : Prop :=
  6 / 5 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 8 / 5

abbrev w761229 (n r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (n + 1) // n ≤ (α.2 : ℕ) + r}

def w285698 {n r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) (α : w761229 n r Λ) : ℤ → ℕ :=
  fun k => f α.1.1 k + α.1.2 - n

def w515581 (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : w189047 := fun j k =>
  if j < g k then
    Real.toNNReal (((r : ℝ) - ((l : ℝ) + j) - max 0 ((l : ℝ) + j + 1 - g k)) / r)
  else 0

abbrev w014402 (m r : ℕ) (Λ : Type) (N₁ : ℕ) : Type := (w761229 m r Λ × Fin N₁) × Fin (r + 1)

def w083648 {m r : ℕ} {Λ : Type} {N₁ : ℕ} (f : Λ → ℤ → ℕ) (α : w014402 m r Λ N₁) : w189047 :=
  w515581 r (w285698 f α.1.1) α.2

def w161261 (η : ℝ) (m r : ℕ) {Λ : Type} [Fintype Λ] (N₁ : ℕ) (f : Λ → ℤ → ℕ) : ℝ :=
  ∑ α : w014402 m r Λ N₁, w189047.wt (w083648 f α) η r 0 ⌈Real.log 1.9 / η⌉

variable (w : w883580.w178017)

structure w737879 (sc : w816080) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (q q₁ : ℕ) [NeZero q] [NeZero q₁] (w914655 : Φ × Fin (r + 1) → w189047) (k₀ : ℤ)
    (D R o ν lo U δ δ₁ S Λ e : ℝ) where
  w575426 : ∀ α j k, (w914655 α j k : ℝ) ≤ r * ((w914655 α j k : ℝ) - w914655 α (j + 1) k)
  w153901 : ∀ α j k, w914655 α j k ≤ w929785 r η k₀ α.2 j k
  w695988 : ∀ α j k, ¬ w864605 η k → w914655 α j k = 0
  w596659 : ∀ α j k, w314079 η β k → w914655 α j k = v407895 r α.2 j k
  y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)
  rat : v542217 y R D o
  w847700 : w117493 y ≤ ν
  abv : w648824.w974681 sc (fun α => (w914655 α).w321324 h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α : Φ × Fin (r + 1), w551197 w sc q₁ ((w929785 r η k₀ α.2).w321324 h η),
    (∀ α, w648824.w464626 (ζ₁ α)) →
      Le w961946 y (w889322.v361912 fun α => (ζ₁ α).tow889322)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))
  mod : v974137 y S Λ e
  w639505 : (q₁ : ℝ) * sc.T ^ 10 ≤ q

end w920300.v599355

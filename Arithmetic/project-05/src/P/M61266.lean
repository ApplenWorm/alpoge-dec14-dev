module
public import P.M77144
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w387988

open w351061

def w980919 (κ C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 0 < N → N.Coprime g → w629289 g N ≤ k →
    (N : ℝ) ≤ C g k * (w856042 N : ℝ) ^ (κ g k)

def w348403 (Q : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N y q : ℕ, N.Coprime g → w629289 g N ≤ k → 2 ≤ y →
    N = y ^ q → q ≤ Q g k

def w877837 (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 2 ≤ N → N.Coprime g → w629289 g N ≤ k →
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ Real.log N ≤ L g k * p

def w369032 (κ : ℕ → ℕ) (k : ℕ) : ℕ := ∑ n ∈ Finset.range (k + 2), κ n

def w452992 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  g * (∑ n ∈ Finset.range (k + 2), C n) * g.factorial ^ w369032 κ k + g

def w239361 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  max (w369032 κ k) 1 + Nat.log 2 (max (w452992 C κ g k) 1) + 1

def w180961 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  Nat.log 2 (max (w452992 C κ g k) 1) + 1 + 2 * max (w369032 κ k) 1

def w620837 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → w729694 n (κ n) (C n)) →
    w980919 (fun _ k ↦ w369032 κ k) (w452992 C κ)

def w774989 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → w729694 n (κ n) (C n)) →
    w348403 (w239361 C κ)

def w712645 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → w729694 n (κ n) (C n)) →
    w877837 (w180961 C κ)

def w665710 : Prop :=
  ∀ κ C : ℕ → ℕ, Computable κ → Computable C →
    Computable₂ (w452992 C κ) ∧ Computable₂ (w239361 C κ) ∧
      Computable₂ (w180961 C κ)

def w490240 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → w729694 n (κ n) (C n)) → w182961 →
    w980919 (fun _ k ↦ w369032 κ k) (w452992 C κ)

def w487405 : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, w980919 κ C →
    w348403 (fun g k ↦ max (κ g k) 1 + Nat.log 2 (max (C g k) 1) + 1)

def w962324 : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, w980919 κ C →
    w877837 (fun g k ↦ Nat.log 2 (max (C g k) 1) + 1 + 2 * max (κ g k) 1)

end w387988

module

public import P.M82827

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w080086

abbrev w651222 := Fin 2 × Bool
abbrev w379801 (g : ℕ) := Fin 2 → Fin g
abbrev w552288 (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g
abbrev v879065 (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

def w544040 (s : w379801 g) (l : w651222) : w552288 g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

def v614483 (e : v879065 g) : w552288 g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def w412903 (Q : Type) [DecidableEq Q] (z : w651222 → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

def v094498 (g : ℕ) (Q : Type) [DecidableEq Q] (x : v879065 g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def v923275 [Fintype Q] [DecidableEq Q] (B : w379801 g → (w651222 → Q) → ℚ) (x : v879065 g → Q) : ℚ :=
  ∑ e : w552288 g → Q, if ∀ p, e (v614483 p) = x p then ∏ s, B s fun l => e (w544040 s l) else 0

def w983708 (L : Fin 3 → (w651222 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : w651222 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def w433116 (L : Fin 3 → (w651222 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : w651222 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

abbrev w624524 (g k : ℕ) := w379801 g → Fin 3 → Fin (k + 1)

def v108763 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (w651222 → Q) → ℚ) (τ : w624524 g k) : (v879065 g → Fin k → Q) → ℚ :=
  v923275 fun s => w983708 L k fun c => τ s c

def w403448 (g k j A A' : ℕ) : Finset (Fin j → w624524 g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure v265048 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (w651222 → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = w412903 Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

noncomputable def w917702 (s : w379801 g) : v297605 := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

noncomputable def w134817 (e : w552288 g) : v297605 :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev w566519 (m : ℕ) := Fin 2 → Fin (4 * m + 1)

noncomputable def w301100 {m : ℕ} (p : w566519 m) : v297605 := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def v394629 (m : ℕ) (a b : Bool) : w566519 m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : w379801 (2 * m)) (l : w651222) : w566519 m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def w545243 {m : ℕ} (e : v879065 (2 * m)) : w566519 m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def v382616 {a h : ℕ} (s : w379801 (a * h)) : w379801 a := fun i => (s i).divNat

def w387122 {a h : ℕ} (e : v879065 (a * h)) : v879065 a := (e.1, e.2.1, e.2.2.divNat)

def v026118 {m : ℕ} (d : w566519 m → w566519 m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (v394629 m a b, v394629 m (!a) (!b))) → d p q ≤ dist (w301100 p) (w301100 q)

def w461774 {m : ℕ} (d : w566519 m → w566519 m → ℝ) : ℝ :=
  d (v394629 m true true) (v394629 m false false) + d (v394629 m true false) (v394629 m false true)

end w080086

end w357961

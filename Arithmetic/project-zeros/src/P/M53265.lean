module

public import P.M61536
public import P.M70545
public import P.M17294

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open w903466

abbrev w992292 (E : Finset ℝ) : Type := Bool ⊕ E

abbrev w152394 (ρ κ : Type) (I : Finset w656522) (j : ℕ) : Type := (κ ⊕ ρ) × w199009 I j

variable {ρ κ : Type}

def w315550 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ)
    (ω : w731238 I j) :
    w992292 E → w152394 ρ κ I j
  | .inl false => (.inl i, ω.w501155 ⊥)
  | .inl true => (.inr r, ω.w501155 ⊥)
  | .inr e => (.inl i, ω.w501155 (s.x i e))

def w158275 [Fintype ρ] [Fintype κ] (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ)
    (z : w992292 E → w152394 ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : w731238 I j, if z = w315550 s I E j r i ω then (s.v r i : ℚ) else 0

def w420562 (E : Finset ℝ) (j : ℕ) (L : ℝ) : w992292 E → v297605
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * v489123 j, 0]

def w219733 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) :
    w992292 E → w152394 ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - w514920 (s.x i) I j
  | _, _ => 0

def w926334 [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ)
    (I : Finset w656522) (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ *
    (φ.w167355 (w158275 s I E j) (w219733 s I E j) - L * (Real.log (Fintype.card ρ) + w156585 I j))

def w652370 : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def v349236 (I : Finset w656522) (E : Finset ℝ) (x : w142571 w656522) : Prop :=
  x.v887503 ∧ x.w892331 I ∧ w947874 x E

structure w525525 (w559729 : Flat) where
  M : w322504.{0} ℚ
  mass : M.v296260 = 1
  F : w142571 w656522 → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → w142571 w656522) (a : κ → ℝ)
    (g : Equiv.Perm (v257026 w656522)), (∀ i, (x i).v887503) → w663204 g →
    w322504.w553964 (w104239 v fun i => (F ((x i).move g)).step (a i)) =
      w322504.w553964 (w104239 v fun i => (F (x i)).step (a i))
  normal : w159699 w142571.v887503 F
  add : ∀ (I I' : Finset w656522) (x x' : w142571 w656522), x.v887503 → x'.v887503 → x.w892331 I → x'.w892331 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : w313321 w142571.v887503 F
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 w656522 ρ κ)
      (I : Finset w656522) (E : Finset ℝ),
    s.v225906 (v349236 I E) →
    Tendsto (fun p : ℕ × ℕ => w926334 (w819932 w559729.tov412880 (w420562 E p.2 p.1)) s I p.2 p.1) w652370
      (𝓝 (w445076 F s))

end w357961.v174784

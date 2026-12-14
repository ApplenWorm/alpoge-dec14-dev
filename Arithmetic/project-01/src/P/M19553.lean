module
public import P.M39483
public import P.M49949
public import P.M78757
public import P.M03278
public import P.M10795

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open Matrix Complex MvPolynomial

variable {g M : ℕ}

def w007723 (C : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < C g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ∏ i, w844885 Y U i i ≤ C g * Y.det

def w269652 (g : ℕ) : ℝ :=
  (4 / 3 : ℝ) ^ (g * (g - 1) / 2)

def w204720 : Prop :=
  w007723 w269652

def w312704 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c g * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def w620392 (C : ℕ → ℝ) (g : ℕ) : ℝ :=
  1 / (C g * (g.factorial * g + 1))

def w388006 : Prop :=
  ∀ C : ℕ → ℝ, w007723 C → w312704 (w620392 C)

def w305356 : Prop :=
  ∀ c : ℕ → ℝ, w826121 → w312704 c → w293708 →
    w486979 fun g => min (c g) (1 / 2)

def w879054 (g : ℕ) (c : ℝ) : ℝ :=
  ∑' m : Fin g → ℤ, (∑ i, (m i : ℝ) ^ 2) *
    Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2))

def w249641 (g : ℕ) (c : ℝ) : ℕ :=
  ⌊4 * g / c ^ 2 + 4 * (Fintype.card (Option (w574215 g)) + 1) *
    ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
      w879054 g c) + 1⌋₊ + 1

def w952278 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      ∃ f : Frame g M, w593078 M τ f ≠ 0

def w537781 : Prop :=
  w952278 w249641

def w958583 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ f : Frame g M, w593078 M τ f ≠ 0

def w869609 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), w826121 → w486979 c →
    w952278 M₁ → w598195 →
      w958583 fun g => 2 * max (M₁ g (c g)) 1

def w946791 (g : ℕ) (c : ℝ) : ℝ :=
  ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))

def w119285 (g : ℕ) (c : ℝ) : ℕ :=
  ⌊2 * w946791 g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2

def w813510 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      (∃ c' : w935068 g M, δ ≤ ‖w667951 M τ c'‖) ∧
      (∀ c' : w935068 g M, ‖w667951 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (w935068 g M), w699993 M T →
        ‖eval (w453003 M τ) (w787330 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def w150324 : Prop :=
  w813510 w119285

def w224569 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (w479845 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧ eval x (w787330 T) ≠ 0) →
        x ∈ w479845 g M

def w028953 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), w826121 → w486979 c →
    w772475 → w555604 → w813510 M₁ →
      w224569 fun g => 2 * max (M₁ g (c g)) 1

def w490670 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (w405514 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧ eval x (w787330 T) ≠ 0) →
        x ∈ w479845 g M

def w539849 : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, w185192 → w597083 → w958583 L₁ →
    w555604 → w224569 L₂ → w221952 →
      w761454 → w587018 → w816565 →
        w490670 fun g => L₁ g * L₂ g

def w626260 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (w537183 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧
        eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) → x ∈ w537183 g M

def w828688 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), w826121 → w486979 c →
    w720074 → w555604 → w436434 → w813510 M₁ →
      w626260 fun g => 2 * (M₁ g (c g) + 1)

def w076006 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (w351290 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧
        eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) → x ∈ w537183 g M

def w723074 : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, w815292 → w842130 →
    w958583 L₁ → w555604 → w436434 →
      w626260 L₂ → w221952 → w761454 →
        w587018 → w816565 → w076006 fun g => L₁ g * L₂ g

def w402324 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∃ h : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ,
      (∃ τ, w137641 τ ∧ eval (w167748 M τ) h ≠ 0) ∧
      ∀ x : w935068 g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ,
          (∀ τ, w137641 τ → eval (w167748 M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, w137641 τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * w667951 M τ c)
            (fun f => s ^ w277345 g * w593078 M τ f)

def w653695 : Prop :=
  ∀ L : ℕ → ℕ, w076006 L → w446931 →
    w402324 fun g => 4 * L g

def w256247 (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    w700251 c τ → ∀ κ : ℝ, K g c ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def w811298 (g : ℕ) (c : ℝ) : ℝ :=
  (2 * g + 1) / c ^ 2

def w570815 : Prop :=
  w256247 w811298

def w676360 (N₀ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ a b : ℕ, N₀ g c ≤ a → N₀ g c ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      ∀ F : (Fin g → ℂ) → ℂ, w182735 (a + b) τ F → F ∈ w837763 a b τ

def w177486 : Prop :=
  ∀ K : ℕ → ℝ → ℝ, w741458 → w757716 → w929700 →
    w256247 K → w676360 fun g c => ⌈2 * K g c⌉₊ + 1

def w269228 (N₀ : ℕ → ℕ) : Prop :=
  ∀ g a b : ℕ, N₀ g ≤ a → N₀ g ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ F : (Fin g → ℂ) → ℂ, w182735 (a + b) τ F → F ∈ w837763 a b τ

def w480240 : Prop :=
  ∀ (c : ℕ → ℝ) (N₀ : ℕ → ℝ → ℕ), w826121 → w486979 c →
    w676360 N₀ → w696175 →
      w269228 fun g => max (N₀ g (c g)) 1

end w439130.w611278.w960567

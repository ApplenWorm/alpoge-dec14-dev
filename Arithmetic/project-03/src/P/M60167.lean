module
public import P.M39483
public import P.M47655
public import P.M35908
public import P.M49949
public import P.M84517
public import P.M10795

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open MvPolynomial Matrix

variable {g M : ℕ}

def w181586 (g M : ℕ) : Prop :=
  ∀ x ∈ closure (w399290 g M),
    (∃ T : Finset (w935068 g M), w699993 M T ∧
      eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) →
    (∃ c : w935068 g M, x (Sum.inr c) ≠ 0) → x ∈ w399290 g M

def w351830 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → w935068 g M, w938599 M τ z I ≠ 0

def w366504 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      (∃ c' : w935068 g M, δ ≤ ‖w667951 M τ c'‖) ∧
      (∀ c' : w935068 g M, ‖w667951 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (w935068 g M), w699993 M T →
        ‖eval (w453003 M τ) (w787330 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def w699917 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w137641 τ' →
    (∀ p q, w807951 2 τ τ' (w030968 τ M p q) (w030968 τ' M p q)) →
      ∀ z, ∃ z', w807951 2 τ τ' z z'

def w532281 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w137641 τ' → w760747 M τ τ' →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      w823174 (M * 2) γ ∧ τ' = w004090 γ τ

def w691067 (g M : ℕ) : Prop :=
  ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, w137641 τ₁ → w137641 τ₂ → w760747 M τ₁ τ₂ →
    ∀ z, ∃ z', w807951 M τ₁ τ₂ z z'

def w980309 (k : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < k g ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ y : w935068 g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (w935068 g 2) ℂ, G.IsHomogeneous (k g) →
        (∀ z, eval (w352600 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • w352600 2 τ z

def w755114 (m : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → 0 < m g N k ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (w935068 g N) ℂ), w137641 τ →
      G.IsHomogeneous k →
      (∀ p q, eval (w352600 N τ (w030968 τ (m g N k) p q)) G = 0) →
        ∀ z, eval (w352600 N τ z) G = 0

def w032329 (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ g N : ℕ, 2 ≤ N → 0 < K g N ∧ ∀ M : ℕ, 0 < M → K g N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 (M * N) γ → ∃ ε : w935068 g M → ℂ,
        (∀ c c', w244907 M N c c' → ε c = ε c') ∧
        ∀ τ, w137641 τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, w304546 M (w004090 γ τ) (A *ᵥ z) c = h z * ε c * w304546 M τ z c

def w675514 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → w406385 g M

def w584600 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → w691067 g M

def w407705 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → w011239 g M hM

def w100754 (L B B' : ℕ → ℕ) (g : ℕ) : ℕ :=
  L g * (2 * max (B g) 1) * (4 * max (B' g) 1)

def w298266 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (g : ℕ) : ℕ :=
  Nat.lcm (2 * m g 2 (k g)) (K g 2)

def w716223 (L L' : ℕ → ℕ) (g : ℕ) : ℕ :=
  2 * Nat.lcm 4 (Nat.lcm (L g) (L' g))

def w317082 : Prop :=
  w032329 fun _ N => 2 * N

def w161438 : Prop :=
  w906586 → w252866 → w009592 →
    w891226 → w455215 → w285509 →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ), w980309 k →
      w755114 m → w032329 K →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → K g 2 ∣ M → w691067 g M

def w001394 : Prop :=
  w826121 → w772475 → w639254 →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → w994254 g c →
      (∀ M : ℕ, B ≤ M → w351830 g c M) →
      ∀ M : ℕ, 0 < M → 2 * max B 1 ∣ M → w028479 g M

def w503891 : Prop :=
  w826121 → w772475 → w639254 →
    w461697 →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → w994254 g c →
      (∀ M : ℕ, B ≤ M → w366504 g c M) →
      ∀ M : ℕ, 0 < M → 4 * max B 1 ∣ M → w181586 g M

def w858458 : Prop :=
  w142711 → w808318 → w555604 → w639254 →
    w221952 → w761454 → w587018 →
    w816565 →
    ∀ g M : ℕ, 0 < M → w679792 g M → w028479 g M →
      w181586 g M → w406385 g M

def w740542 : Prop :=
  w446931 → w545736 → w252866 → w518047 →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → w406385 g M → w691067 g M →
      w403209 g M hM → w280386 g M hM

def w505388 : Prop :=
  w001394 → w503891 → w858458 →
  w808318 →
    ∀ (L B B' : ℕ → ℕ) (c : ℕ → ℝ),
      (∀ g, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → w679792 g M) →
      w486979 c →
      (∀ g M : ℕ, B g ≤ M → w351830 g (c g) M) →
      (∀ g M : ℕ, B' g ≤ M → w366504 g (c g) M) →
      w675514 (w100754 L B B')

def w062583 : Prop :=
  w740542 → w036464 → w821816 → w252866 →
    ∀ L L' : ℕ → ℕ, w675514 L → w584600 L' →
      w407705 (w716223 L L')

end w439130.w611278.w960567

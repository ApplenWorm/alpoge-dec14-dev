import P.M77914
import P.M51821
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140.v804606
open _root_.NumberField Matrix

def w040129 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
    (w461042 : FinitePlace K → Fin n → Fin R), v249888 L T w254510 w461042 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), w226327 (w911996.w539137 L T w254510 w461042) a b x lam

def w459421 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def w750765 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), w107569 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
      (w461042 : FinitePlace K → Fin n → Fin R), v249888 L T w254510 w461042 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), w226327 (w911996.w539137 L T w254510 w461042) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + w289223 (w911996.w539137 L T w254510 w461042) a b| ≤ C n R d * w111614 K h₁

def w432913 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def w425427 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), w107569 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
      (w461042 : FinitePlace K → Fin n → Fin R), v249888 L T w254510 w461042 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), w226327 (w911996.w539137 L T w254510 w461042) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ w502884 (w911996.w539137 L T w254510 w461042) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((w911996.w539137 L T w254510 w461042).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * w111614 K h₁) * min (lam i) (lam j)

def w641208 : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    w976337 s (M * N) = w976337 s M * w976337 s N ∧ w976337 s (1 : Matrix (Fin n) (Fin n)
        A) = 1 ∧
    ∀ u : Fin s → Fin n → A, v633096 (fun b => M *ᵥ u b) = w976337 s M *ᵥ v633096 u

def w939032 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def w589174 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def w284861 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) →
        K),
      ξ ≠ 0 ∧ v818239 ξ = v818239 (v633096 (w209229 u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ w513829 : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = v633096 (fun a : Fin (n - k) => u (J.orderEmbOfFin w513829 a))

def w967569 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), w107569 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
      (w461042 : FinitePlace K → Fin n → Fin R), v249888 L T w254510 w461042 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), w226327 (w911996.w539137 L T w254510 w461042) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -w289223 (w911996.w539137 L T w254510 w461042) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (w111614 K h₁ + Real.log (w285502 T) + S₀) ≤ h →
      v818239 (v633096 (w209229 x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def w235643 (w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ w075691 : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + w075691 n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, w939421 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def w148568 : Prop :=
  ∀ (w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ w075691 : ℕ → ℕ → ℕ → ℕ), w155753 w939421 → w750765 C₃ →
    w425427 w075691 → w641208 → w939032 → w589174 →
        w284861 → w967569 (w235643 w939421 C₃ w075691)

def w191038 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), w107569 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
      (w461042 : FinitePlace K → Fin n → Fin R), v249888 L T w254510 w461042 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), w226327 (w911996.w539137 L T w254510 w461042) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * v818239 (v633096 (w209229 x k hk.le)) + C n R d * w111614 K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      w190604 L (v633096 (w209229 x k hk.le)) = Submodule.span K {v633096 (w209229 x k hk.le)}

def w193761 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    w107569 L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), w833705 L T →
      v394824 T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def w306568 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ v818239 y ≤ v394824 T

def w159629 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      w107569 (fun r j => (m r : K) * L r j) (C n R d * (1 + w224273 L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + w224273 L)

def w858582 (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, w467041 w (μ • x) ≤ Real.exp (v818239 x + C d * (1 + Real.log |(discr K :
          ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, w369295 v (μ • x)

def w414760 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w694788 : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + w694788 d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def w346304 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w694788 : ℕ → ℕ), w040129 →
    w750765 C₃ → w191038 C₇ → w193761 → w306568 →
        w159629 Cₛ → w858582 w694788 →
    w967569 G → w609771 (w414760 G C₃ C₇ Cₛ w694788)

def w944903 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def w061974 : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), v818239 (fun i => ι (x i)) = v818239 x

def w995126 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    v818239 (fun i => g (x i)) = v818239 x

def w055654 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (w646365 z) ≤ (Module.finrank ℚ M : ℝ) * v818239 y + Real.log (Module.finrank ℚ M)

def w255117 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e
      t) + d.factorial + 1

def w844842 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ →
      ℕ), w609771 A → w944903 C → w061974 →
    w995126 → w055654 → w243343 (w255117 A C)

end w403962.w560503

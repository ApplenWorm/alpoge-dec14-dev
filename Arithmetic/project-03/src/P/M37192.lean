module
public import P.M34499
public import P.M98793

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial v160468

namespace Cone

variable (𝒞 : Cone)

def w880395 (c : ℕ) : Prop :=
  ∃ q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ),
    (∀ y, 𝒞.wt y = 0 →
      (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) ∧
    ∑ y with 𝒞.wt y = 0, (q y).natDegree ≤ c

def w711445 (g e b p₁ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ),
    root.IsWeightedHomogeneous 𝒞.v668546 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₁ < p → (q.map (Int.castRingHom (w080701.w702044 p))).Separable ∧
      ∀ ω : w080701.w702044 p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : w192698 (w080701.w702044 p)) (𝒜 : v420879 𝒮),
          Nonempty (𝒞.w194004 (𝒞.w878996 root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.v668546 p = (p * e + b : ℕ)

structure w894104 {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → w300491 p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ) (P : 𝒞.Φ → v129527 k 𝒞.depth) : Prop where
  homogeneous : ∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.v668546 v.1.1 * p ^ v.1.2) w
  w991492 : ∀ f, weightedTotalDegree (fun v => v.1.2) (P f) ≤ g
  exists_ne_zero : ∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0
  cross : ∀ (S : Type) [CommRing S] [Algebra k S] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.w884527 y →
    ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')
  scale : ∀ (S : Type) [CommRing S] [Algebra k S] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.w884527 y →
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev k _ (fun l => t ^ 𝒞.v668546 l * y l) (P f) = ev k _ y (P f)

end Cone

namespace w451509

def w484341 (p₁ b c : ℕ) : ℕ := max p₁ (b + c)

def w918905 (p₁ b s : ℕ) : ℕ := w484341 p₁ b (s * s)

def w466132 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ c : ℕ), 0 < g → 𝒞.w711445 g e b p₁ →
    𝒞.w880395 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.w276765 g e b' fun _ => p₀ p₁ b' c

def w063618 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ s : ℕ), 0 < g → 𝒞.w711445 g e b p₁ →
    𝒞.w016848 s → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.w276765 g e b' fun _ => p₀ p₁ b' s

def w925842 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' c : ℕ) (p₁ : ℕ → ℕ), 𝒞.w276765 g e b p₁ →
    𝒞.w880395 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.w276765 g e b' fun d => p₀ (p₁ d) b' c

end w451509

end w439130.w611278

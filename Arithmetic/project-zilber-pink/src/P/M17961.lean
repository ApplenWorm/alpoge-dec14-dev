module
public import P.M15964

@[expose] public section

noncomputable section

universe u

namespace w439130.w611278.v100749

open w768258

def w995667 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → w529999 ι B),
    (w496534 n c → w496534 (n + 1) (w103277 c)) ∧
    (w614657 μ c → w614657 μ (w103277 c))

def w594807 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B]
    (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → w529999 ι B),
    w103277 (w732006 vertex c) + w732006 vertex (w103277 c) = c

def w947641 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → w529999 ι B),
    w496534 n c → w614657 μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    w496534 (n - 1) (w732006 (w795137 i₀) c) ∧
      w614657 μ (w732006 (w795137 i₀) c)

def w072169 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → w529999 ι B),
    w496534 n c → w614657 μ c → w103277 c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, w496534 (n - 1) b ∧ w614657 μ b ∧ w103277 b = c

def w871935 : Prop :=
  w594807.{u} → w947641.{u} → w072169.{u}

def w982804 : Prop :=
  w246979.{u} → w995667.{u} → w263774.{u} → w111489.{u} →
    w595709.{u} → w796582.{u} → w072169.{u} → w093761.{u}

end w439130.w611278.v100749

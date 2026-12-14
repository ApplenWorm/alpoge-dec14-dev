module
public import P.M25699
public import P.M62184

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core w439130.w966260.v534810 MvPolynomial

def w809924 {γ ι : Type} (c : γ → ℤ) : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial (Empty ⊕ ι) ℤ :=
  eval₂Hom C (Sum.elim (fun g => C (c g)) fun i => X (.inr i))
structure w440010 {γ Φ B : Type} {s : ℕ} (𝓖 : v827334 γ s Φ B) (c : γ → ℤ) (𝓜 : v827334 Empty s Φ B) : Prop where
  tree : 𝓖.inv = 𝓜.inv ∧ 𝓖.fr = 𝓜.fr ∧ 𝓖.root = 𝓜.root ∧ 𝓖.par = 𝓜.par ∧ 𝓖.pos = 𝓜.pos ∧ 𝓖.u = 𝓜.u ∧ 𝓖.u' = 𝓜.u' ∧ 𝓖.w353116 = 𝓜.w353116
  poly : w809924 c 𝓖.dl = 𝓜.dl ∧ 𝓖.W.map (w809924 c) = 𝓜.W ∧ (∀ f, (𝓖.el f).map (w809924 c) = 𝓜.el f ∧
    (𝓖.mp f).map (w809924 c) = 𝓜.mp f) ∧ ∀ β, w809924 c (𝓖.P β) = 𝓜.P β
def w158574 : Prop := ∀ {γ Φ B : Type} {s : ℕ} (𝓖 : v827334 γ s Φ B) (c : γ → ℤ) (𝓜 : v827334 Empty s Φ B), w440010 𝓖 c 𝓜 →
  (𝓜.w165908 Empty.elim → 𝓖.w165908 c) ∧ (∀ (S : Type) [CommRing S] (t : Fin s → S), w294026 c t 𝓖.dl = w294026 Empty.elim t 𝓜.dl ∧
    𝓖.W.map (w294026 c t) = 𝓜.W.map (w294026 Empty.elim t) ∧ ∀ f, (𝓖.mp f).map (w294026 c t) = (𝓜.mp f).map (w294026 Empty.elim t)) ∧
  ∀ (L : Type) [Field L] [NumberField L] (t : Fin s → ℚ) (ϑ : L), 𝓖.val c t ϑ = 𝓜.val Empty.elim t ϑ
abbrev v115311 (Φ B : Type) (s b : ℕ) := ((Bool ⊕ Φ × Bool) × Fin (b + 1) × (Fin s → Fin (b + 1))) ⊕ B × (Option (Fin s) → Fin (b + 1))
def w995731 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s b : ℕ), ∃ 𝒢 : Set (v827334 (v115311 Φ B s b) s Φ B), 𝒢.Finite ∧
  (∀ 𝓖 ∈ 𝒢, w674945 ((s + 1) * b + 1) 𝓖) ∧ ∀ (X : ℕ) (𝓜 : v827334 Empty s Φ B), w158794 X b 𝓜 →
    ∃ 𝓖 ∈ 𝒢, ∃ c, w440010 𝓖 c 𝓜 ∧ ∀ g, (c g).natAbs ≤ X ^ b

def w256349 : Prop := w158574 → w995731 → w796835

end w439130.w966260.w930355

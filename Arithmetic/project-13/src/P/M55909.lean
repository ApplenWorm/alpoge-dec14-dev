import P.M33004

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w151598
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w439130.w906888 w903466

def w358677 : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : w322504.{0} (w080701.w702044 p)} {κ : ℝ}
  (X : w248723 m Ω κ) {Φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : w891323 (n := m + 1) (fun z => (X.w284285 z).map h) D c,
      ∀ ξ, u.U ξ = w472139 (fun z => (X.w284285 z).map h) D ξ

def w329271 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → w131897 → ZMod (p ^ n)) (d : w704127 ζ κ j E)
  (D c : ℕ) (u : ∀ β, w891323 (d.v663616 β) D c),
    ∃ w : w592318 d.w281695 D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = w836132 fun β => ((u β).U (ξ β)).1

def w060368 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → v608917 p), w012146 (Matrix.of (G.v099498 dep y fun α : G.w536022 dep => Pi.single α (1 : v608917 p)))

def w377113 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n)
  (ξ : w672285 W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.w536022 dep → w131897 → ZMod (p ^ n))
  (y : ι → v608917 p) (hj : ∀ β : w846893.v973332 dep, β.1.2 < n), w970193 ζ ξ κ → w369767 (fun ω α => E α ω) →
    w012146 (Matrix.of (G.v099498 dep y fun α : G.w536022 dep => Pi.single α (1 : v608917 p))) →
    w268456 ξ E y ∅ = 0 ∧ ∀ (β : w846893.v973332 dep) (T : Finset (w846893.v973332 dep)), β ∉ T →
      w268456 ξ E y (insert β T) =
        ξ E (w442346 β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1) ⊞₂ w268456 ξ E y T

def w472802 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ζ : w745122 W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → w131897 → ZMod (p ^ n)) (d : w704127 ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, w891323 (d.v663616 β) D c) (ξ : w846893.w300491 p σ (w646443 p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = t β ⊞₂ cone T) →
    (∀ β, w633124 ((u β).U (ξ β)).1 (d.v663616 β 0).up (t β) ε) →
    ∀ T, w633124 (w836132 fun β => ((u β).U (ξ β)).1) (w616670 ζ j E 0 (w344779 T) 0) (cone T) (T.card * ε)

def w770553 : Prop :=
  w358677 → w329271 → w060368 → w377113 → w472802 → w950152

end w439130.w906888.w731238.w151598

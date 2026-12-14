module

public import P.M98024

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

def w032032 {L : Type*} [w694147 L] (z : w560912 L) (R : ℝ) : Prop :=
  z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def w322661 {L : Type*} [w694147 L] (z : w560912 L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ w032032 z R

variable {K : Type} [Field K] [Infinite K]

structure w326873 (M : w322504.{0} K) (hM : M.v296260 = 1) where
  S : Type
  [rk : w694147 S]
  w263693 : v296260 S = 1
  ev : K → S →o M.Sub Unit
  w415611 : ∀ s x, val (ev s x) = val x
  w450188 : ∀ s, ev s ⊤ = ⊤
  w220534 : BoundedLatticeHom (M.Sub Unit) S
  w688575 : ∀ s U, ev s (w220534 U) = U
  dg : S → ℝ≥0∞
  w537502 : ∀ U, dg (w220534 U) = 0
  w930467 : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞),
    Tendsto (fun i => w919496.v560712 (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤
      dg x + dg y
  push : ∀ φ : M.tov747052.Hom M.tov747052,
    (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := M) (φ.app ι A) = w322504.w553964 A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧
      (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : w904492.v999155 M k), ∃ h : w560912 S,
    (∀ s a, ev s (h.step a) = ((D.h hM).v892529 (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).v201174 ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = w560912.v777704 (U v)) →
      (∀ v, D.g v = w904492.w004295 (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ w530770 (w560912.v777704 x) h
attribute [instance] w326873.rk

namespace w326873
variable {M : w322504.{0} K} {hM : M.v296260 = 1} (L : w326873 M hM)
def w649606 (s : K) (ξ : w560912 L.S) : M.F := w560912.v470658 (L.ev s) (L.w415611 s) (L.w450188 s) ξ
def w991640 (ξ : w560912 L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem w024155 (U : M.Sub Unit) : val (L.w220534 U) = val U := by
  rw [← L.w415611 0, L.w688575]
def w291354 (x : M.F) : w560912 L.S :=
  w560912.v470658 (⟨L.w220534, OrderHomClass.mono L.w220534⟩ : M.Sub Unit →o L.S) L.w024155 L.w220534.map_top' x
variable {ι : Type} [Fintype ι]
def w707904 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : w560912 L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.w649606 (ν i) ξ) ^ 2) / 2 + ϑ * (L.w991640 ξ).toReal
def w357619 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : w560912 L.S) : ℝ :=
  (𝔼 i, w530770 (z i) (L.w649606 (ν i) ξ)) - ϑ * (L.w991640 ξ).toReal
def v210510 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : w560912 L.S) : Prop :=
  L.w991640 ξ ≠ ∞ ∧ ∀ ζ, L.w991640 ζ ≠ ∞ → L.w707904 ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.w707904 ν ϑ z ζ
end w326873

open Classical in
def v234420 {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end w357961.w080701

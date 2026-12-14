module

public import P.M81603
import P.M16301
import P.M60512

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
def w673397 (x y : w560912 L) : ℝ := ∫ p, p.1 * p.2 ∂w663959 x y
theorem w616879 (x y : w560912 L) : w823143 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂w663959 x y :=
  w371586.w616879 x y
theorem w170618 (x y : w560912 L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => w919496.rel (x.step a) (y.step (a - r)) :=
  w371586.w170618 x y r
theorem w888895 (x y : w560912 L) (r : ℝ) (hr : 0 ≤ r) :
    w282760 x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂w663959 x y :=
  w371586.w888895 x y r
theorem w119537 (x y : w560912 L) : IntegrableOn (w282760 x y) (Set.Ioi 0) :=
  w371586.w119537 x y
theorem w621175 {S : Sublattice L} {x y : w560912 L} (hx : (Set.range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (v078602 x y).step c ∈ S :=
  w575358.w621175 hx hxS hyS c
theorem v469900 (x y : w560912 L) : v078602 x y = v078602 y x :=
  w575358.v469900 x y
theorem w577358 (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : w560912 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : w615686 deg x + w615686 deg y ≤ w615686 deg (v078602 x y) :=
  w575358.w577358 deg S h0 sup hx hy hxS hyS
theorem w658064 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (x y : w560912 L) :
    w663959 (comp φ hφ x) (comp ψ hψ y) = (w663959 x y).map fun p => (φ p.1, ψ p.2) :=
  w575358.w658064 φ ψ hφ hψ x y
theorem w494806 (x : w560912 L) : w663959 x x = x.v008408.map fun a => (a, a) :=
  w575358.w494806 x
theorem w895427 (s t : ℝ≥0) (x y : w560912 L) :
    w663959 (v563462 s x) (v563462 t y) = (w663959 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  w575358.w895427 s t x y
theorem w793837 (x y : w560912 L) :
    w663959 x (v078602 x y) = (w663959 x y).map fun p => (p.1, p.1 + p.2) :=
  w575358.w793837 x y
theorem w862918 (x y : w560912 L) : (v078602 x y).v008408 = (w663959 x y).map fun p => p.1 + p.2 :=
  w575358.w862918 x y
theorem w183086 (z : w560912 L) {x y : w560912 L} (hx : (Set.range x.step).Finite)
    (hy : (Set.range y.step).Finite) :
    w673397 z x + w673397 z y ≤ w673397 z (v078602 x y) :=
  w575358.w298352 z hx hy
end w560912

end w357961

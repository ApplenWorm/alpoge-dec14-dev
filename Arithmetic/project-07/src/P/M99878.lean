module

public import P.M44585
import P.M68411
import P.M06609
import P.M72803

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
open w903466
theorem w541394 (x y : w560912 L) : x ⊞₂ y = v078602 x y := by
  have left : dist x (v563462 (1 / 2) (v078602 x y)) ≤ 1 / 2 * dist x y := (w927665.w163662 x y).le
  have right : dist (v563462 (1 / 2) (v078602 x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, v469900, w927665.w163662, dist_comm]; linarith
  rw [box, v767560.mid, ← v767560.w626702 (by norm_num) left right, ← v050755, ← mul_smul]
  norm_num
theorem w823686 (x y : w560912 L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [w541394, w358225]
theorem w360990 (x y : w560912 L) : w530770 x y = ∫ p, p.1 * p.2 ∂w663959 x y := by
  rw [w530770, w225675, w225675, v974325, w927665.w656578, w927665.w656578, w927665.w561736, ← w673397]
  ring
theorem w773403 (x y : w560912 L) : (x ⊞₂ y).v008408 = (w663959 x y).map fun p => p.1 + p.2 := by
  rw [w541394, w862918]
theorem w927244 (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : w560912 L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    w615686 deg x + w615686 deg y ≤ w615686 deg (x ⊞₂ y) := by
  rw [w541394]
  exact w577358 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem w743507 (A : ℝ≥0) : LipschitzWith 1 (v311397 A : w560912 L → w560912 L) := w927665.w743507 A
theorem w387374 (A : ℝ≥0) (x : w560912 L) : dist x (x.v311397 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.v008408 :=
  w927665.w387374 A x
theorem w756577 {δ θ : ℝ} (hδ : 0 < δ) (x : w560912 L) : dist x (x.v189190 δ θ hδ) ≤ δ * √(v296260 L) :=
  w927665.w756577 hδ x
theorem w357627 (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : w560912 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    w615686 deg x + w615686 deg y ≤ w615686 deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [w541394]
  exact ⟨w577358 deg P h0 sup hx hy hx' hy', w621175 hx hx' hy'⟩
theorem w570544 {x x' y y' : w560912 L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [w541394, w541394]; exact w927665.v539261 h h'
theorem w693026 (x y : w560912 L) : w663959 x (x ⊞₂ y) = (w663959 x y).map fun p => (p.1, p.1 + p.2) := by
  rw [w541394, w793837]
theorem w618397 (x : w560912 L) (c : ℝ) : x ⊞₂ const c = x.v933416 c := by rw [w541394, w927665.v740152]
theorem w861523 (x y : w560912 L) (c : ℝ) : x.v933416 c ⊞₂ y = (x ⊞₂ y).v933416 c := by
  rw [w541394, w541394, w927665.w795778]
theorem w595814 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (h : w143928 (φ + ψ)) (x : w560912 L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [w541394, w927665.w035470]
theorem w566749 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (h : w143928 (φ + ψ)) (V x : w560912 L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [w541394, w541394, w541394, w927665.w344297]
theorem v637671 (h : w143928 id) (x : w560912 L) : comp id h x = x := w927665.v637671 h x
theorem w141597 (t : ℝ≥0) (h : w143928 fun a => t * a) (x : w560912 L) : t • x = comp _ h x := w927665.w967083 t h x
theorem w789865 (A : ℝ≥0) (h : w143928 fun a => max (-A) (min A a)) (x : w560912 L) : v311397 A x = comp _ h x :=
  w927665.w789865 A h x
theorem w559687 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (x : w560912 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.v008408 := w927665.w559687 φ ψ hφ hψ x
theorem w996392 {φ : ℝ → ℝ} (h : w143928 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : w560912 L → w560912 L) := w927665.w996392 h hK
theorem w805022 (x : w560912 L) : Tendsto (fun A : ℝ≥0 => v311397 A x) atTop (𝓝 x) := w927665.w805022 x
theorem w363269 {x y : w560912 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.v933416 δ) (h₂ : y ≤ x.v933416 δ) :
    dist x y ≤ δ * √(v296260 L) := w927665.w363269 hδ h₁ h₂
theorem v826455 : IsClosed {p : w560912 L × w560912 L | p.1 ≤ p.2} := w927665.v826455
theorem w521216 {S : Set L} (hS : w919496.v510590 S ⊆ S) : IsClosed {x : w560912 L | ∀ a, x.step a ∈ S} :=
  w927665.w521216 hS
end w560912

end w357961

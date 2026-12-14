module
public import P.M18644
public import P.M92575
public import P.M38897
public import P.M79788
public import P.M39147
public import P.M12198
public import P.M42964

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w598833 (k : ℕ →₀ ℤ) (w : w617383 p m) (j : ℕ) : w509634 (X.v945348 k) p fun _ (_ : Unit) => X.ζ (v642264 w j) := by
  exact w823370.w598833 X k w j

theorem w043292 (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → w617383 p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    w509634 (X.v945348 k) p fun _ (_ : Unit) => w381257 Finset.univ fun i => a i • X.ζ (v642264 (w i) (j i)) := by
  exact w525703.w043292 X k w j a

theorem w345092 (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.v945348 k).up.v008408 {a} = 0 := by
  exact w707106.w345092 X hκ hk a

theorem w472317 (k k' : ℕ →₀ ℤ) : (X.v945348 (k + k')).up = (X.v945348 k).up ⊞₂ (X.v945348 k').up := by
  exact w702770.w472317 X k k'

theorem w066176 {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.v945348 k).up = w381257 k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (v657442 (v663444 l : w617383 p m)) := by
  exact w702770.w066176 X hk

theorem w584902 {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : w509634 (X.v945348 k) p y) (t : ι → (w702044 p)ˣ) :
    w249114 p (fun D i => w287216 ((X.v945348 (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => w287216 ((X.v945348 k).tor p D (t i)) • y D i := by
  exact w497843.w584902 X h t

end w920300.w047857

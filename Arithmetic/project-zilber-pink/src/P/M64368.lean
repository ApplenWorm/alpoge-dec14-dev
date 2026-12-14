module

public import P.M61352
import P.M90351

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω M : w322504.{0} (w702044 p)} {κ : ℝ}

private theorem w494212 {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → w816164 Ω)
    (hL : ∀ z, (L z).w807418 = (L 0).w807418)
    {Φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 Φ)
    (w692588 : ∀ ξ ε, w623087 (w287216 ((w472139 L D ε)⁻¹ * (w472139 L D ξ)⁻¹ * w472139 L D (ξ + ε)) • (L 0).up)
      (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, w623087 (w287216 (w472139 L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (w891323 (fun z => (L z).map h) D c) := by
  obtain ⟨co, w803227, g, g', w067924, w006465⟩ :=
    w059339 (fun z => (L z).map h) D fun z => congrArg (w169362 h) (hL z)
  refine ⟨⟨w472139 _ D, w841286 _ _, co, w803227, g, g', w067924, w006465, fun ξ ε => ?_, fun z => ?_⟩⟩
  · change w623087 (_ • w169362 h (L 0).up) (w169362 h (L 0).up) _
    rw [← w698757 L D h, ← w698757 L D h, ← w698757 L D h, ← map_inv, ← map_inv, ← map_mul,
      ← map_mul, ← w166058, w088271]
    exact w692588 ξ ε
  · change w623087 (_ • w169362 h (L 0).up) (w169362 h (L z).up) _
    rw [← w698757 L D h, ← w166058, w088271]
    exact pt z

theorem w811536 (hp : p ≠ 2) (X : w248723 m Ω κ) {Φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (w891323 (n := m + 1) (fun z => (X.w284285 z).map h) D c) := by
  obtain ⟨c₁, h₁⟩ := X.w139080 hp
  obtain ⟨c₂, h₂⟩ := X.w140472 hp
  refine ⟨max c₁ c₂, (h₁.and h₂).mono fun D hD => w494212 X.w284285
    (fun z => (X.w152944 z).trans (X.w152944 0).symm) h
    (fun ξ ε => (hD.1 (ξ, ε)).mono (by gcongr; apply le_max_left))
    fun z => (hD.2 z).mono (by gcongr; apply le_max_right)⟩

end w357961.w560388

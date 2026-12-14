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

private theorem w494212 {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → w816164 Ω) (hL : ∀ z, (L z).w807418 = (L 0).w807418)
    {Φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 Φ)
    (w692588 : ∀ ξ ε, w623087 (w287216 ((w472139 L D ε)⁻¹ * (w472139 L D ξ)⁻¹ * w472139 L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, w623087 (w287216 (w472139 L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (w891323 (fun z => (L z).map h) D c) := by
  obtain ⟨co, w803227, g, g', w067924, w006465⟩ := w059339 (fun z => (L z).map h) D fun z => congrArg (w169362 h) (hL z)
  refine ⟨⟨w472139 _ D, w841286 _ D, co, w803227, g, g', w067924, w006465, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (w088271 h).2 (w692588 ξ ε)
    have inv : ∀ η, Units.map (w520144 Φ).toMonoidHom (w472139 L D η)⁻¹ = (w472139 (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (w698757 L D h η))
    rwa [w166058, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, w698757 L D h] at this
  · have := (w088271 h).2 (pt z)
    rwa [w166058, w698757 L D h] at this

theorem w811536 (hp : p ≠ 2) (X : w248723 m Ω κ) {Φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (w891323 (n := m + 1) (fun z => (X.w284285 z).map h) D c) := by
  obtain ⟨c₁, w692588⟩ := X.w139080 hp
  obtain ⟨c₂, pt⟩ := X.w140472 hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [w692588, pt] with D w692588 pt
  refine w494212 X.w284285 (fun z => (X.w152944 z).trans (X.w152944 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (w692588 (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end w357961.w560388

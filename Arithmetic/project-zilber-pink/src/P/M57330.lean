module

public import P.M74262

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] (Λ : w143928 K) {M : w322504.{0} K}

def w657597.at (𝔟 : w657597 M) (Λ : w143928 K) (f : ℕ) : OnePoint K → M.Sub Unit :=
  fun s => 𝔟.v892529 (v749107 (Λ.v485831 f s))
def w623087 (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : w657597 M) (ε : ℝ) : Prop :=
  𝔟.w015542 ∧ ∀ s, w919496.v560712 (x s) (𝔟.at Λ f s) ≤ ε
def w738137 (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, w623087 Λ x f 𝔟 ε
def w775528 (Λ : w143928 K) (M : w322504.{0} K) : Type := {x : OnePoint K → M.Sub Unit // w738137 Λ x}

namespace w775528
variable {Λ}
instance : PartialOrder (w775528 Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : w775528 Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y :=
  Subtype.ext (funext h)
theorem w708718 {𝔟 : w657597 M} (h : 𝔟.w015542) (f : ℕ) : w738137 Λ (𝔟.at Λ f) :=
  fun _ hε => ⟨f, 𝔟, h, fun s => (w919496.w445792 _).trans_le hε.le⟩
def gen (Λ : w143928 K) (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : w775528 Λ M := ⟨_, w708718 h f⟩
def v857391 (x : w775528 Λ M) : ℝ := w322504.w553964 (x.1 OnePoint.infty)
def v201174 (x : w775528 Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : w657597 M) (_ : w623087 Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.v201174 / Λ.Q f)
def _root_.w357961.w904492.w657597.w407179 (𝔟 : w657597 M) (Λ : w143928 K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.v748064 (w004295 (Λ.v485831 f s)) (Λ.Q f • z) / Λ.Q f
end w775528
end w904492
end w357961

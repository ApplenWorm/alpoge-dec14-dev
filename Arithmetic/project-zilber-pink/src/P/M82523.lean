module
public import P.M14359

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

abbrev w628217 (Λ : w143928 K) (M : w322504.{0} K) := w560912 (w775528 Λ M)

namespace w628217
def v892529 (ξ : w628217 Λ M) (s : OnePoint K) : M.F := w560912.v470658 (w775528.ev s) (w775528.w415611 s) (w775528.w040380 s) ξ
theorem w024155 (S : M.Sub Unit) : val (w775528.w220534 Λ S) = val S :=
  (w775528.w415611 OnePoint.infty (w775528.w220534 Λ S)).symm
def w220534 (Λ : w143928 K) (z : M.F) : w628217 Λ M :=
  w560912.v470658 (⟨w775528.w220534 Λ, OrderHomClass.mono (w775528.w871293 Λ M)⟩ : M.Sub Unit →o w775528 Λ M) w024155 w775528.w070763 z
def v748064 (s : OnePoint K) (z : M.F) (ξ : w628217 Λ M) : ℝ := w560912.w615686 (w775528.v748064 s z) ξ
def v593690 (ξ : w628217 Λ M) : ℝ≥0∞ := ∫⁻ a, w775528.v201174 (ξ.step a)
def w106031 (ξ : w628217 Λ M) : Prop := ξ.v593690 ≠ ∞
def v201174 (ξ : w628217 Λ M) : ℝ := ξ.v593690.toReal
def w943908 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : w628217 Λ M) : ℝ := ∑ v ∈ N, v748064 v (z v) ξ - ξ.v201174
def hom {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (ξ : w628217 Λ M) : w628217 Λ N :=
  w560912.v470658 (w775528.hom φ hφ) (w775528.w806261 φ hφ) (w775528.w400185 φ hφ) ξ
def w091073 [DecidableEq K] (γ : GL (Fin 2) K) (ξ : w628217 Λ M) : w628217 Λ M :=
  w560912.v470658 (w775528.w091073 γ).toOrderEmbedding.toOrderHom (w775528.w353860 γ) (w775528.w091073 γ).map_top ξ
def v254319 (ξ : w628217 Λ M) : w628217 Λ M := w560912.v470658 w775528.v254319.toOrderEmbedding.toOrderHom w775528.w160725 w775528.v254319.map_top ξ
def w954380 {N : w322504.{0} K} (d : w322504.w976979 M N) (ξ : w628217 Λ M) : w628217 Λ N :=
  w560912.v470658 (w775528.w954380 d) (w775528.w453174 d) (w775528.w784232 d) ξ
end w628217
theorem w569116.w477700 (c : w569116 M) (Λ : w143928 K) (f : ℕ) : w023178 fun a => w775528.gen Λ f (c.step a) (c.deg a) := by
  have w220534 : ∀ S (h : (w657597.const S : w657597 M).w015542), w775528.gen Λ f _ h = w775528.w220534 Λ S := fun S _ =>
    w775528.ext fun _ => w657597.w166962 S _
  let F : w657597 M → w775528 Λ M := fun x => ⨆ (y : w657597 M) (hy : y.w015542) (_ : y ≤ x), w775528.gen Λ f y hy
  have hF : ∀ x hx, F x = w775528.gen Λ f x hx := fun x hx => le_antisymm
    (iSup_le fun _ => iSup_le fun _ => iSup_le fun h s => w657597.v422210 h _)
    (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le le_rfl le_rfl)))
  convert c.w566989 F
    (fun x y hxy => iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun h => ⟨h.trans hxy, le_rfl⟩)
    (by rw [hF (w657597.const ⊤) (c.low.choose_spec ▸ c.deg _), w220534, w775528.w070763])
    (by rw [hF (w657597.const ⊥) (c.high.choose_spec ▸ c.deg _), w220534, w775528.w985357]) using 2 with a
  exact (hF _ (c.deg a)).symm
def w569116.w034975 (c : w569116 M) (Λ : w143928 K) (f : ℕ) : w628217 Λ M := (c.w477700 Λ f).w392085

end w904492
end w357961

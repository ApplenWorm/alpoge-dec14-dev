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
theorem w024155 (S : M.Sub Unit) : val (w775528.w220534 Λ S) = val S := rfl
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
  have const : ∀ a S, c.step a = w657597.const S → w775528.gen Λ f (c.step a) (c.deg a) = w775528.w220534 Λ S := fun a S h =>
    w775528.ext fun s => (congrArg (fun 𝔟 => w657597.at 𝔟 Λ f s) h).trans (w657597.w166962 S _)
  refine w023178.v415705 (fun a b h s => w657597.v422210 (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans w775528.w070763) (c.high.imp fun a h => (const a _ h).trans w775528.w985357)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => w775528.ext fun s => congrArg (fun 𝔟 => w657597.at 𝔟 Λ f s) (h b hb)⟩
def w569116.w034975 (c : w569116 M) (Λ : w143928 K) (f : ℕ) : w628217 Λ M := (c.w477700 Λ f).w392085

end w904492
end w357961

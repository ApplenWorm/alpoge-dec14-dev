import P.M34877
import P.M36625
import P.M83926
import P.M45729

set_option autoImplicit false
noncomputable section
namespace w837530
open Matrix w581521 w175273 w175273.w892357
open w399838 (w524132 w265480 w886645 w733626 w224615 v080436)
open w228282.w642562 (w870640 w022064 ht w909225 w654877 w337852)
def w272498 : Prop := ∀ (K k : w870640) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = w228282.w642562.w773707 K ξ \ {ξ} →
  (∀ w005195 ∈ T, ∀ (k' : w870640) [NumberField k'], k ≤ k' → (∀ i, w005195 i ∈ k') → w654877 k' (w337852 ξ w005195) (lam w005195)) →
    w909225 k ≤ w909225 K + 2 * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ w005195 ∈ T, lam w005195
variable (F : ℕ → ℕ) (S : w911996)
def w241899 : Prop := ∀ D M R, w224615 D R → v080436 M R → ∀ y ∈ D.X, ∀ (k : w870640) [NumberField k] (η : Fin ((S.C D).r M) × Fin ((S.C D).r M) → k),
  (S.C D).ζ 3 ∈ k → (S.C D).ζ M ∈ k → (∀ i, (η i : ℂ) = w022064 ((S.C D).θ M y) i) →
  (∃ ξ, w830832 (S.C D) y k ξ ∧ ht η ≤ F R * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation ((F R).factorial : ℂ) = 1 →
    w337852 (w022064 ((S.C D).θ M y)) (w022064 ((S.C D).θ M y')) O → w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y')) O ∧
      (¬ H.w839332 (S.C D) y O → y' ∈ w581521.w059429 (D.w499190 3) {y} → y' ∈ w581521.w059429 (D.w499190 M) {y})
def w248441 : Prop := ∀ D R, w224615 D R → ∃ c, w399838.Z.w328335 (S.C D) c F (F R)
def w413808 : Prop := ∀ F S, w886645 F → w399838.w451509 F S → w248441 F S → w241899 (w733626 F) S
def w395385 : Prop := w272498 → ∀ F S, w886645 F → w399838.w451509 F S → w248441 F S → w493620 (w399838.v023688 (w733626 (w733626 F))) S
def w113487 : Prop := w272498 → w196864
def w158598 : Prop := w272498 → ∀ F S, w028937 F S → w399838.w276988.w775187 F → w269973 F S → w493620 F S → w882008 (w399838.v023688 (w733626 F)) S
def w609407 : Prop := w272498 → w948981 (fun F S => w510712 F S ∧ w536742 F S ∧ w241899 F S ∧ w033789 F S ∧ w269973 F S ∧ w493620 F S ∧ w882008 F S) fun F S => w721227 F S ∧ w052837 F S
def w894673 : Prop := w860035 → w895279 → w369628 → ∀ F S, w028937 F S → w455825 F S → w133879 F S → w211209 (w399838.v023688 (w733626 F)) S
def w533422 : Prop := w948981 (fun F S => w399838.w937554 F ∧ w455825 F S) w724384
end w837530

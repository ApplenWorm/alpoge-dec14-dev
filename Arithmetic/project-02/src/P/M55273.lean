import P.M02339
import P.M91589

noncomputable section

namespace w439130.w705092.w374723
open v746865
open w772194 (v506607)

def v570895 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (y : X → v506607 (d + 2))
  (b : Fin n → Fin (d + 2)) (Λ : X → ℝ), U.w712291 → U.w919787 y → U.Indep (fun i x => y x (b i)) 1 →
    ContinuousOn Λ U.Ω → U.w618655 Λ → ∃ g ∈ U.v179057 (Λ + (n + 1 : ℝ) • v034202 y), g ≠ 0

def v267884 : Prop := ∀ (n d e : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (y : X → v506607 (d + 2))
  (κ : X → ℝ) (b : Fin n → Fin (d + 2)), U.w712291 → U.w919787 y → U.Indep (fun i x => y x (b i)) 1 →
  U.w487496 y κ → (∀ ε > (0 : ℝ), U.w618655 (κ - v034202 y + ε • U.α)) → U.w618655 ((e : ℝ) • v034202 y - U.α) →
    ∀ j : ℕ, ∃ h ∈ U.v832321 ((j + n + 3 : ℝ) • κ - (j : ℝ) • v034202 y), h ≠ 0

def w759841 : Prop := w693080 fun {_ K} _ _ _ _ {_ _ y _} A U c => ∀ m j : ℕ,
  (∃ h ∈ U.v832321 ((m : ℝ) • A.v668546 U c - (j : ℝ) • v034202 (w703009.v821038 y)), h ≠ 0) → ∃ f : K, f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ a,
      O.valuation (y a ^ j * f) ≤ O.valuation (A.w569275 b) ^ m

def w192028 : Prop := v602443 → w558446 → w677248 → v570895
def w127923 : Prop := v602443 → v570895 → v267884
def w758550 : Prop := v602443 → w586472 → w512201 → w920481 → w759841
def w100964 : Prop := w857359 → w572412 → w198344 → w524132 → w999350 → w555688 → v717034 → w512201 →
  w920481 → w759841 → v267884 → v240081 → v204334 → w079098

end w439130.w705092.w374723

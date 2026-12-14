module
public import P.M33516

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w579866
open NumberField w681870 Dual

def w572506 : Prop := w872074 → w129274 fun L K F _ _ _ _ _ _ _ ψ =>
  ∀ (g : ℕ) (m : w219925 L K g) (O : ValuationSubring K), w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) →
    (∀ c : L, algebraMap L K c ∈ O) →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (O' : ValuationSubring K') (c : L') (n : ℕ) (A : Fin n → K') (f : Fin n → Fin g → K'),
      w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ Algebra.IsAlgebraic K K' ∧
      O'.comap (algebraMap K K') = O ∧ (∀ l : L', algebraMap L' K' l ∈ O') ∧ c ≠ 0 ∧
      (∀ j, A j ∈ O' ∧ ∀ i, f j i ∈ O') ∧
      algebraMap L' K' c • m.w876779 L' K' =
        ∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)

def w524318 : Prop := ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field L']
  [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (O : ValuationSubring K),
  w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → (∀ c : L, algebraMap L K c ∈ O) →
    ∀ z : K', ((algebraMap K K').comp O.subtype).IsIntegralElem z →
      z ∈ Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K'))

def w118863 : Prop := ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K)
  (O' : ValuationSubring K'), Algebra.IsAlgebraic K K' → O'.comap (algebraMap K K') = O →
    ∀ y ∈ O', ∃ r s : K', ((algebraMap K K').comp O.subtype).IsIntegralElem r ∧
      ((algebraMap K K').comp O.subtype).IsIntegralElem s ∧ s ≠ 0 ∧ s⁻¹ ∈ O' ∧ y * s = r

end w439130.w611278.w561494.w579866

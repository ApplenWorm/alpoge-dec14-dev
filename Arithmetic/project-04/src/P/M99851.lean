module
public import P.M24128

@[expose] public section

noncomputable section

namespace w439130.w611278

namespace w219925

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

def smul (m : w219925 L K g) (c : L) (hc : c ≠ 0) : w219925 L K g where
  ring := m.ring
  w045900 := m.w045900
  isFractionRing := m.isFractionRing
  coord := m.coord
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := algebraMap L m.ring c * m.coeff
  coeff_ne_zero := by
    refine mul_ne_zero ?_ m.coeff_ne_zero
    intro h
    apply hc
    have h' := congrArg (fun x : m.ring => (x : K)) h
    simpa using h'

def v489398 (m : w219925 L K g) : ⋀[K]^g Ω[K⁄L] :=
  (m.coeff : K) • exteriorPower.ιMulti K g fun j => KaehlerDifferential.D L K (m.coord j : K)

def w379608 (m m' : w219925 L K g) : Prop := m.v489398 = m'.v489398

end w219925

namespace w219925

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g)

open IsDedekindDomain NumberField

def w319386 {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L K']
    [Algebra L' K'] [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) :
    Set ℝ :=
  {s : ℝ | ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
    (∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O) ∧
    (m.w588572 w w' O).Nonempty ∧ BddBelow (m.w588572 w w' O) ∧ s = sInf (m.w588572 w w' O)}

end w219925

end w439130.w611278

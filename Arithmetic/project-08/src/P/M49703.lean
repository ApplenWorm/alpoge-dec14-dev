module
public import P.M22951

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def w950417 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (ξ : L), W.Δ ≠ 0 → p.Prime → w336002 ≤ p →
    IsPrimitiveRoot ξ 12 → addOrderOf T = p → (∀ w ∈ S, w548279 W p T w) →
      ht (w420111 W) ≤ log p ^ 3 ∨
        (∑ w ∈ S, (w698702 w (algebraMap F L (w420111 W * (w420111 W - 1728))) : ℝ) *
          log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (w420111 W) / 5000 + log p ^ 3

def w893431 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    w854032 ≤ p → 120 * finrank ℚ F + 1 < p → ¬ w763110 W p →
      w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + log p ^ 2

def w628066 : Prop :=
  w293809 → w912795 → w634010 → w950417 → w878901 →
    w017667 → w308041 → w249815 → w339591 → w893431 →
      w647633

end w387988

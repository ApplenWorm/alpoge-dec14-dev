module
public import P.M77087
public import P.M75466
public import P.M92068
public import P.M09124
public import P.M81003

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime]

theorem w088986 (k : ℕ) {f : ℝ → ℝ≥0} (hf : w485894 p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * w734125 k f μ ∂w099946 p) -
        (k : ℝ) ^ 2 * (∫ μ, (w734125 k f μ : ℝ) ^ 2 ∂w099946 p + ∫ μ, ((f - w734125 k f) μ : ℝ) ^ 2 ∂w099946 p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (w734125 k f μ : ℝ) - f μ) :=
  w827800.w828306 k hf

variable {W : w630197 p} [W.IsDense] (D : v873289 W)

theorem w618888 {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : w485894 p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (w501775 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : w131897 → ZMod p} (he : w369767 (v908891 e₁ e₂))
    (s : ℤ) :
    dist (w512847 p (v645675.v272779 k) (fun v => D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.w173384 (w734125 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.w173384 (f - w734125 k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p :=
  w827800.w306329 D hk hkp hf hfμ hhi w501775 he s

omit [W.IsDense] in
theorem w786634 {k : ℕ} (hkp : k ≤ p) (E : w904492.v999155 W.M k)
    (hg : ∀ v, E.g v = w837720 _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) :
    (E.h W.mass).v892529 ((s : w702044 p), 1) = w512847 p (v645675.v272779 k) E.z s :=
  (w994040 p (v645675.w224038 (w702044 p) p hkp) W.mass E
    (fun v => (hg v).trans (v645675.w248672 (w702044 p) v)) s).symm

omit [W.IsDense] in
theorem w765536 (c : Core W) {k : ℕ} (hkp : k ≤ p) (E : w904492.v999155 W.M k)
    (hg : ∀ v, E.g v = w837720 _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) (x : Fin k → c.W'.M.F) :
    dist ((E.h W.mass).v892529 ((s : w702044 p), 1)) (c.v133105 (w512847 p (v645675.v272779 k) x s)) ≤
      ∑ v, dist (E.z v) (c.v133105 (x v)) := by
  have hc := v645675.w224038 (w702044 p) p hkp
  have h : c.v133105 (w512847 p (v645675.v272779 k) x s) = w512847 p (v645675.v272779 k) (fun v => c.v133105 (x v)) s :=
    (w342852 p hc c.φ (c.w553964 Unit) x s).symm
  rw [w786634 hkp E hg s, h]
  exact w511303 p hc _ _ s

end w883580

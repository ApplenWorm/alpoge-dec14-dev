module

public import P.M93831
public import P.M11466

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w513466

open w883580 w357961 w357961.w080701 w903466

theorem w229510 (w : w178017) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (p : ι → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).v463997 = 0) {R δ : ℝ} (B e : ι → ℝ) (hp : ∀ i ∈ s, w.v090508 (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (ν : v746865.v001272 w.A) :
    ∑ i ∈ s, w228578 ν (p i) - ∑ i ∈ s, B i - N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) -
        2 * (∑ i ∈ s, e i + 4 * N * δ) * w606687 ν ≤ w228578 ν (w381257 s p) := by
  classical
  obtain ⟨v, w573381, hdist, w937869⟩ := w858911 w s hs p hp0 B e hp hδ hδ1 hR rfl rfl
  have hD : 0 ≤ w.d.D v := w.d.w285291 w573381.fin
  have h1 := w937869 ν
  rw [w662189, Finset.sum_sub_distrib] at h1
  have w082701 := w874321 ν
  have h2 := (abs_le.mp (w799140 ν v (w381257 s p))).2
  have h3 := mul_le_mul_of_nonneg_right hdist w082701
  have w076856 : 0 ≤ ∑ i ∈ s, e i + 4 * N * δ := le_trans dist_nonneg hdist
  have h4 := mul_nonneg w076856 w082701
  nlinarith

end w920300.w513466

end

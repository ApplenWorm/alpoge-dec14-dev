module
public import P.M62837
import P.M93082

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w670120.w667590
open w357961 w903466 w080701
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w802991 (E : h.w555175 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.w081161 E s W) (hk : 1 ≤ k) (n : ℤ) :
    w322504.w553964 (w569962.w868010 E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * w322504.w553964 (W (n - 3)) := by
  classical
  have w424931 : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      w322504.w553964 ((E.z v).step ((m : ℝ) * s v - i)) ≤ w322504.w553964 (W (m - 2)) := by
    intro v m i hi
    apply w322504.w168669
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), w322504.w553964 ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * w322504.w553964 (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), w322504.w553964 ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), w322504.w553964 (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (w424931 v m i (Finset.mem_range.mp hi)).trans (w322504.w168669 (hW.anti (by omega)))
      _ = (s v : ℝ) * w322504.w553964 (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : w322504.w553964 (w569962.w868010 E s (n - 2) 1) ≤ w322504.w553964 (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : w569962.w868010 E s (n - 2) 1 ≤ w569962.w211527 E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (w322504.w168669 hle).trans ?_
    unfold w569962.w211527
    rw [w904492.w042289.w669972 (w904492.w042289.w489767 (w904492.w879700 (E.det v0) 1)), w904492.w918782,
      Fin.sum_univ_one]
    apply w322504.w168669
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := w569962.w842134.w062563 E s (n - 1) (∑ v, s v + 1)
  have h2 := w569962.w842134.w062563 E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end w883580.Field.w670120.w667590

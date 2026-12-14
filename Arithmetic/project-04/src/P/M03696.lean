import Mathlib
import P.M20694
import P.M08580
import P.M94823

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial

variable {L : Type} [Field L]

theorem w182288 [CharZero L] {m : ℕ} {w131897 : L[X][X]} (w186381 : w030724 m w131897) :
    ((w195482 w131897 ∩ w195482 (derivative w131897)).Finite ∧
        (w195482 w131897 ∩ w195482 (derivative w131897)).ncard ≤ 2 * m ^ 3) ∧
      ∀ x : L, w131897.leadingCoeff.eval x ≠ 0 → (w131897.map (evalRingHom x)).Splits →
        (∀ y : L, (x, y) ∈ w195482 w131897 → (x, y) ∉ w195482 (derivative w131897)) →
        {y : L | (x, y) ∈ w195482 w131897}.ncard = w901615 w131897 := by
  classical
  refine ⟨?_, ?_⟩
  · have w046396 : derivative w131897 ∈ box m m := by
      show w166291 (derivative w131897) ≤ m ∧ w901615 (derivative w131897) ≤ m
      refine ⟨C.w767609.mpr (fun j => ?_), ?_⟩
      · rw [coeff_derivative, ← Nat.cast_succ]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, add_zero]
        exact (C.w767609.mp le_rfl (j + 1)).trans w186381.2.2.1
      · exact (natDegree_derivative_le w131897).trans ((Nat.sub_le _ _).trans w186381.2.2.2.2)
    have hdvd : ¬ w131897 ∣ derivative w131897 := by
      intro h
      have hb : 1 ≤ w901615 w131897 := w186381.2.2.2.1
      have w795580 : w131897.natDegree ≠ 0 := by
        intro h0
        have : w901615 w131897 = 0 := h0
        omega
      have w579870 : derivative w131897 ≠ 0 := fun h0 => w795580 (natDegree_eq_zero_of_derivative_eq_zero h0)
      have e1 := natDegree_le_of_dvd h w579870
      have e2 := natDegree_derivative_lt w795580
      omega
    have hfin : (w195482 w131897 ∩ w195482 (derivative w131897)).Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (m + m) + 1)
      have := w171972 w186381 w046396 hdvd t (fun z hz => ht hz)
      omega
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have := w171972 w186381 w046396 hdvd hfin.toFinset (fun z hz => (Set.Finite.mem_toFinset hfin).1 hz)
    calc _ ≤ m ^ 2 * (m + m) := this
      _ = 2 * m ^ 3 := by ring
  · intro x hlc w217862 hno
    obtain ⟨f, hf⟩ : ∃ f : L[X], f = w131897.map (evalRingHom x) := ⟨_, rfl⟩
    rw [← hf] at w217862
    have w795580 : f.natDegree = w901615 w131897 := by
      rw [hf]
      exact natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [coe_evalRingHom])
    have hfne : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at w795580
      have := w186381.2.2.2.1
      omega
    have w000881 : ∀ y, f.eval y = evalEval x y w131897 := fun y => by rw [hf, map_evalRingHom_eval]
    have w267732 : ∀ y, (derivative f).eval y = evalEval x y (derivative w131897) := fun y => by
      rw [hf, derivative_map, map_evalRingHom_eval]
    have w622330 : f.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro y
      rw [count_roots]
      by_contra hlt
      push_neg at hlt
      obtain ⟨hr, hdr⟩ := (one_lt_rootMultiplicity_iff_isRoot hfne).1 hlt
      rw [IsRoot.def, w000881] at hr
      rw [IsRoot.def, w267732] at hdr
      exact hno y hr hdr
    have w181343 : {y : L | (x, y) ∈ w195482 w131897} = ↑f.roots.toFinset := by
      ext y
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hfne, IsRoot.def, w000881]
      exact Iff.rfl
    rw [w181343, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup w622330,
      ← w217862.natDegree_eq_card_roots, w795580]

end w018216

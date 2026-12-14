import P.M20203
import P.M49711
import P.M32220

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w116163 : w791722 := by
  intro G hG L Ω F _ _ _ _ _ _ t hB X b S M hM s W hs hW
  have hV := hM.tow398337
  have one : ∀ i, s i ≠ 0 → v885827 b.1 (fun q => M.v i (q * s i)) W := fun i hi => by
    obtain ⟨g, grp, -⟩ := (hG L Ω F t hB X b).2 S _ hV i
    obtain ⟨r, e, he, on⟩ := (G.w290733 L Ω F t hB b _ _ g).2.2.1 W hW
    obtain ⟨c, hc0, hc⟩ := hV.w130503 grp hi
    refine ⟨r, fun l => c • e l, ?_, fun a => ?_⟩
    · rw [← he, ← Set.smul_set_range, Submodule.span_smul_eq_of_isUnit _ c hc0.isUnit]
    · simp only [smul_comm _ c, ← Finset.smul_sum]
      rw [smul_mul_assoc, ← mul_smul_comm, map_mul, hc, mul_one, on]
  have many : ∀ T : Finset S.ι, T.Nonempty → (∀ i ∈ T, s i ≠ 0) →
      v885827 b.1 (fun q => T.sup fun i => M.v i (q * s i)) W := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton i => simpa using one i
    | cons i T hi _ ih =>
      intro h
      simp only [Finset.sup_cons]
      exact (G.w246212.norm Ω F F b.1).inter _ _ W (one i (h i (by simp))) (ih fun j hj => h j (by simp [hj]))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  refine (many (Finset.univ.filter fun i => s i ≠ 0) ⟨i, by simpa using hi⟩ (by simp)).congr fun q _ =>
    le_antisymm (Finset.sup_mono (Finset.filter_subset _ _)) (Finset.sup_le fun j _ => ?_)
  by_cases h : s j = 0
  · simp [h]
  · exact Finset.le_sup (f := fun i => M.v i (q * s i)) (by simpa using h)

end w439130.w902588.v349236

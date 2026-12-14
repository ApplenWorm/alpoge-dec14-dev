import P.M26430
import P.M44677
import P.M50120

noncomputable section

namespace w439130.w902588

open IntermediateField

theorem w675991 : w874261 := by
  intro hc hL hR _ _ hS L Ω _ _ _ t hb a ha
  obtain ⟨N, -, haN, -⟩ := hL L Ω t hb v752461.v906890 {a}
  obtain ⟨w539097, π, hπ⟩ := hR L Ω t hb N
  have := w539097
  have w472461 := hπ.2.2
  set a' : N.1 := ⟨a, haN a (Finset.mem_singleton_self a)⟩
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  set ψ : w877358 L N.1 →₀ ℝ := (v964276 L a').mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero with hψ
  have w990265 : (fun b : w267866 L t => w553964 (b.1 a)) = fun b => ψ (π b) * b.v791575 N := by
    funext b
    rw [hψ, Finsupp.mapRange_apply, v432712 hc.w907986 ha', ← w472461 b a']
  obtain ⟨w983679, w850081⟩ := hS L Ω t hb N π hπ ψ
  rw [w990265]
  refine ⟨w983679, ?_⟩
  rw [w850081]
  have hsum : ψ.sum (fun _ x => x) = ((v964276 L a').v957260 : ℝ) := by
    rw [hψ, Finsupp.sum_mapRange_index (fun _ => rfl), v211053.v957260, Finsupp.sum, Finsupp.sum,
      Int.cast_sum]
  rw [hsum, hc.w962636 L N.1 a' ha']
  simp

end w439130.w902588

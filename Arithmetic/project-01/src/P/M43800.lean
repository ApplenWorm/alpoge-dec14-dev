import P.M51818
import P.M78748

open Matrix

namespace w675311.K

theorem w933187 : v349236 := by
  intro L ι σ Λ _ _ _ _ _ v w173738
  refine ⟨fun k S h => ⟨fun u => ⟨(iSup_congr fun I => congrArg v (v532899.v891008 k S I)).trans (v532899.v574921 w173738 u.1 u.2 fun J : σ → ι => (S.submatrix J id).det), v532899.v709357 w173738 u.1 u.2,
    fun m x => v532899.v574921 w173738 u.1 u.2 x⟩, ?_, fun l => ?_, fun f z => ?_⟩, fun F κ n g b m => ?_⟩
  · refine Eq.trans (iSup_congr fun I => ?_) (Real.iSup_mul_of_nonneg (v.nonneg h.det) fun I : σ → ι => v (S.submatrix I id).det).symm
    rw [← map_mul, ← det_mul]
    rfl
  · obtain ⟨I, e⟩ := v532899.v015178 l
    exact (v.pos e).trans_le (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) I)
  · exact (Real.iSup_le (v532899.only z) (v.nonneg _)).antisymm (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) f)
  · obtain ⟨c, ⟨o, k, e, w456038, w475049⟩, z⟩ := v532899.w881442 (F := F) (κ := κ) w173738 n Finset.univ (fun i _ _ _ => Finset.mem_univ i) g (fun i j => ⟨m i j, b i j⟩)
      fun _ j u => (u (Finset.mem_univ j)).elim
    exact ⟨k, c, e, w475049, fun i j => (w456038 i j).2, fun i j => (o i j).2, fun i j => ⟨(w456038 i j).1, (o i j).1, z i j⟩⟩

end w675311.K

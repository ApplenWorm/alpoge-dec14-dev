import P.M30414

noncomputable section

namespace w439130.w893729.Val

open Module w902588 Polynomial
open scoped Classical

namespace w721559

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w231981 [w030724 k K] (hL : w714992) (X : Frame k K) (y : w877358 k K) : K →ₗ[k] k where
  toFun := X.v163401 y
  map_add' f g := (hL k K X y f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, RingHom.id_apply, smul_eq_mul]
    exact (hL k K X y f 1 c).2

theorem w901248 (X : Frame k K) (c : k) (η : K)
    (hfin : {y : w877358 k K | y.v494659 1 (X.x - algebraMap k K c)}.Finite) :
    w398963 X c η = ∑ y ∈ hfin.toFinset, X.v163401 y η :=
  finsum_mem_eq_finite_toFinset_sum (fun y => X.v163401 y η) hfin

end w721559

open w721559 in
theorem w493233 : w693932 := by
  intro hC hP hO hT hK k K _ _ _ _ X s b hB
  obtain ⟨-, -, -, hfin, -⟩ := hO k K X s b hB
  have hT' := hT k K X s b hB
  refine ⟨fun u => ?_, fun d a ha η hη => ?_⟩
  · refine ⟨∑ i, u i • ∑ y ∈ (hfin (b i)).toFinset, w231981 hC.w848692 X y, fun η hη => ?_⟩
    rw [(hT' η hη).2.2.2 u]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w901248 X (b i) η (hfin (b i))]
    rfl
  · obtain ⟨hlift, θ, hθ, -⟩ := hP k K X
    obtain ⟨a', ⟨ha', w863190⟩, -⟩ := hlift d 0
    have e1 : w076561 X a η = w076561 X a' η :=
      (hθ d a ha ⟨η, hη⟩).trans (hθ d a' ha' ⟨η, hη⟩).symm
    rw [e1, hK k K X s b hB d a' ha' w863190 η hη, (hT' η hη).2.2.2 (fun i => d (b i))]

end w439130.w893729.Val

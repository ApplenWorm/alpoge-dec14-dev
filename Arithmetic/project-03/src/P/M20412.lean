module
public import P.M79652

@[expose] public section

noncomputable section
namespace w439130.v875870.w507369
open NumberField Module TopologicalSpace w667230

theorem w498378 (h : w970764) : w816512 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨Z, w512847, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  refine ⟨Z, w512847, fun F _ _ _ S w988597 w627752 w053395 hK' hD' hA' => ?_⟩
  obtain ⟨C, hC⟩ := H w988597 w053395 (fun _ => w627752) hK' hA' (fun _ => hD') (finrank k F)
  refine ⟨C * (1 + Real.log |(discr F : ℝ)|) + (∑ w ∈ S, w.w370835) / finrank k F,
    fun P hP => ?_⟩
  have key := hC F le_rfl P hP S (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort S (fun w => w627752 F P w - w877358.w370835 w), Finset.sum_sub_distrib,
    sub_div] at key
  linarith

end w439130.v875870.w507369

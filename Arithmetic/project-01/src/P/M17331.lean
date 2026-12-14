module
public import P.M17961

public section

namespace w439130.w611278.v100749

private theorem w428443 {ι B κ : Type*} [LinearOrder ι]
    [CommRing B] {c : Finset ι → κ → w529999 ι B} {J : Finset ι} {l : κ} {a : ι → ℤ}
    (ha : a ∈ (w103277 c J l).coeff.support) :
    ∃ j ∈ J, a ∈ (c (J.erase j) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha
  simp only [w103277, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at ha
  obtain ⟨j, hj, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨j, hj, Finsupp.mem_support_iff.2 fun h => w713276 (by simp [h])⟩

theorem w806771 : w995667 := by
  intro ι B κ _ _ _ n μ c
  refine ⟨fun hc => ⟨fun J w513829 => ?_, fun J l a ha i hi => ?_⟩, fun hc J l a ha => ?_⟩
  · unfold w103277 at w513829
    obtain ⟨j, hj, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero w513829
    rw [← Finset.card_erase_add_one hj, hc.card_eq _ fun h => w713276 (by simp [h])]
  · obtain ⟨j, -, ha⟩ := w428443 ha
    exact hc.w658189 _ l a ha i fun hi' => hi (Finset.mem_of_mem_erase hi')
  · obtain ⟨j, -, ha⟩ := w428443 ha
    exact hc _ l a ha

end w439130.w611278.v100749

module
public import P.M19866

public section

namespace w439130.w611278.w141474

theorem w539873 : w204425 := by
  intro hloc R K _ _ _ g F i
  have := (hloc R K F.injective (F.den i) (F.den_ne_zero i)).1
  have htop : (1 : v108557 K (F.den i)) ∈
      Ideal.map (algebraMap R (v108557 K (F.den i))) (Ideal.span (Set.range F.minor)) := by
    have w346771 : algebraMap R (v108557 K (F.den i)) ∘ F.minor = (F.w382116 i).minor :=
      funext fun E ↦ (F.w532347 i E).symm
    rw [Ideal.map_span, ← Set.range_comp, w346771, (F.w382116 i).w161953]
    exact Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (F.den i)) _).mp htop
  rw [one_mul] at hm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (F.den i)) hm
  refine ⟨n + m, ?_⟩
  rw [pow_add, hn]
  exact Ideal.mul_mem_left _ _ ha

end w439130.w611278.w141474

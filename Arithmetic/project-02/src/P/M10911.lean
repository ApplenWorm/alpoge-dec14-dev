import P.M36065
import P.M54676

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w154582 : w664722 := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R
  refine ⟨fun i => by rw [(h L S').1, (h L S).1, e.w236986, R.val], ?_, fun β hβ => ⟨?_, ?_⟩⟩
  · have h1 : (Finset.univ : Finset S'.ι) = Finset.univ.map e.ι ∪ E.image new := by
      ext i'
      simpa using R.all i'
    have h2 : Disjoint (Finset.univ.map e.ι) (E.image new) := by
      rw [Finset.disjoint_left]
      intro i' h1 h2
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨β, hβ, h3⟩ := Finset.mem_image.mp h2
      exact (R.w215328 β hβ).1 i h3.symm
    change Finset.univ.card = Finset.univ.card + _
    rw [h1, Finset.card_union_of_disjoint h2, Finset.card_map, Finset.card_image_of_injOn R.inj]
  · rw [(h L S').1, (R.w215328 β hβ).2.1, (R.w215328 β hβ).2.2]
    rfl
  · have n1 := (hE β hβ).1
    have ne : S'.w224517 (e.up β) ≠ S'.w224517 (e.up (S.w224517 β)) := fun h =>
      S.w842525.mp n1 (e.up.injective (S'.w818513 h)).symm
    have h1 : ({S'.w224517 (e.up β), S'.w224517 (e.up (S.w224517 β))} : Finset S'.w931005) = S'.v259673.filter fun γ => γ.1 = new β := by
      refine Finset.eq_of_subset_of_card_le (fun γ hγ => ?_) ?_
      · rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Finset.mem_filter.mpr ⟨S'.w093545.mpr ((R.nodes β).mpr n1), (R.cut β hβ).1⟩
        · rw [Finset.mem_singleton.mp hγ]
          exact Finset.mem_filter.mpr
            ⟨S'.w093545.mpr ((R.nodes _).mpr (S.w093545.mpr n1)), (R.cut β hβ).2⟩
      · rw [Finset.card_pair ne]
        exact (R.w215328 β hβ).2.2.le
    intro γ hγ
    have := Finset.ext_iff.mp h1 γ
    simpa [hγ] using this.symm

end w439130.w902588.w281130

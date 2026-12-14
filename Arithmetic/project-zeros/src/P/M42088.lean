module

public import P.M85788
public import P.M35491
public import P.M21443
public import P.M22305

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w560388 w920300.w296662 w920300.w296662.w565755
open w357961.w080701 (w702044 w617383 v663444)

namespace w575546

theorem w671286 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : w617383 p m) = a • v663444 k := by
  simp [v663444, Finsupp.smul_single]

end w575546

open w568932 w575546 in
theorem w347810 : w575546 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => w282259 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, w282259, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, w671286 l _⟩
  · intro l
    rw [w604997, Finset.sum_map_toList w.support fun i => w658767 (w282259 (m := m) i (t i) (m + 1))]
    simp only [w721719 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end w920300.w296662.w565755.v084879

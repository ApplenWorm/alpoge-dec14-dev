module

public import P.M26387
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w823575

variable {p m : ℕ}

theorem w582491 {g : w234091 p m} {i : ℕ} {a : w617383 p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : w151472 g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have w308160 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • v663444 (p := p) (j := m) l := by simp [v663444]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne w308160 hli]

theorem w295315 {g : w234091 p m} {i : ℕ} {a : w617383 p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : w151472 g i) (j : ℕ) :
    v481252 g (v642264 a j) = v642264 a j := by
  rw [v481252, v642264, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, w582491 h0 hi hg]

end w823575

theorem w295492 : w823575 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.w217645 g (Or.inl (w616680 a j)), w823575.w295315 h0 hi hg]

end w920300.w296662.w565755.v084879

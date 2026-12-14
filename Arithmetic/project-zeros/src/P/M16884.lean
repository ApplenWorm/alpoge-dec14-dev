module

public import P.M85788
public import P.M75839
public import P.M21443
public import P.M22305
public import P.M75316
public import P.M03472
public import P.M26108

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w560388 w357961.w080701

namespace w560690

theorem w084357 (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset v642603) :
    ∃ i ∉ L, w573943 p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => w573943 p m ι l) ⁻¹' (I : Set v642603)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (w188164.w957760.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem w525708 {Γ : Type} {h : w328301} {I J : Finset v642603} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : w131897 → Γ} (w512847 : DependsOn Z (J : Set v642603)) : w205776 h Z = Z := by
  have symm := (w046331.w674371.1 (w225091.w956492 hI)).1
  refine funext fun ω => w512847 fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end w560690

open w560690 in
theorem w230427 : w560690 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, w935669, w894497⟩ := w084357 p m ι L I
  have hd : Disjoint {w573943 p m ι i} I := Finset.disjoint_singleton_left.2 w894497
  refine ⟨i, w935669, w525708 hI hd (w108994 (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd

end w920300.w296662.w565755.v084879

module
public import P.M11438

@[expose] public section

noncomputable section
namespace w439130.V.v878938
open w313156 MvPolynomial

theorem w395707 {ι B : Type} [DecidableEq B] (β : ι → B) (H : MvPolynomial ι ℤ)
    (h : ∃ k : B → ℕ, H.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) :
    v721114 β (H.totalDegree + H.support.sup fun α => (H.coeff α).natAbs) H := by
  refine ⟨h, Nat.le_add_right _ _, fun α => ?_⟩
  by_cases hα : α ∈ H.support
  · exact (Finset.le_sup (f := fun α => (H.coeff α).natAbs) hα).trans (Nat.le_add_left _ _)
  · rw [MvPolynomial.notMem_support_iff.mp hα]
    simp

theorem w057239 : w140625 := by
  intro components exit S lead hlead
  obtain ⟨k, M, hM⟩ := components S lead hlead
  refine ⟨k, M, fun G => ?_⟩
  choose e H w152520 hHs w528251 using fun j => exit S lead hlead (M j) (G j)
  choose w hw using fun j => (hHs j).1
  refine ⟨_, ∏ j, H j, Finset.prod_ne_zero_iff.mpr fun j _ => w152520 j,
    w395707 _ _
      ⟨∑ j, w j, IsWeightedHomogeneous.prod _ _ _ fun j _ => hw j⟩, ?_⟩
  intro F _ _ x v hx hn hH
  obtain ⟨j, φ, hφ⟩ := hM F x v hx hn
  have hxj : aeval (x ∘ Sum.inl) (H j) ≠ 0 := by
    rw [map_prod] at hH
    exact Finset.prod_ne_zero_iff.mp hH j (Finset.mem_univ j)
  have w107972 : (fun s => φ ((M j).gen (.inl s))) = x ∘ Sum.inl := funext fun s => hφ (.inl s)
  obtain ⟨z, hG, hq, hX⟩ := w528251 j F φ (w107972 ▸ hxj)
  exact ⟨j, z, hG, hq, fun l => (hX l).imp fun _ h => h.trans (hφ l)⟩

end w439130.V.v878938

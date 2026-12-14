module
public import P.M54818

@[expose] public section

noncomputable section
namespace w439130.w979832.w552837
open w439130.w979832 w439130.w979832.w483981

namespace w823432

private def w075946 : Fin 4 → ℤ := Pi.single 0 1

private def w229760 : (Fin 4 → ℤ) → ℂ := fun x => if x = w075946 then 1 else 0

private lemma w167691 : w075946 ∈ w141157 4 1 := by
  simp [w141157, w248526, w075946, dotProduct, Fin.sum_univ_four, Fintype.mem_piFinset, Fin.forall_fin_succ,
    Pi.single_apply]

private lemma w607283 : w271733 4 1 w229760 = 1 := by
  unfold w271733
  rw [Finset.sum_eq_single_of_mem w075946 w167691]
  · simp [w229760]
  · intro x _ hx
    simp [w229760, hx]

private lemma w930268 : w075430 4 1 w229760 = 1 := by
  unfold w075430 w876987
  have h0 : ∀ x, x ≠ w075946 → ‖w229760 x‖ = 0 := fun x hx => by simp [w229760, hx]
  rw [Finset.sum_eq_single_of_mem w075946 w167691 (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem w075946 w167691 (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem w075946 w167691 (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem w075946 w167691 (fun x _ hx => by simp [h0 x hx])]
  simp [w229760]

end w823432

open w823432 in
theorem w830847 : w823432 := by
  intro K hK ε hε
  have h := hK ε hε 1 w229760 le_rfl
  rw [w930268, w607283] at h
  norm_num at h
  linarith

end w439130.w979832.w552837

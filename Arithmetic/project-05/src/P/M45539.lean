module
public import P.M29323

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w089098

theorem w924688 (h : w094525) : w089098 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1),
      ∃ R : v129527 K (w049505 r m), ev K (w158898 2 (m + 1))
        ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U] (D p K I P) = w569591 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ v957260 p 1 I := w073840 (p := p) (fun _ => zero_le_one) I
    refine h p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * v957260 p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1),
    (if hI : I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1) then R I hI else 0) *
      ev K (w158898 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [w293803, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end w089098

theorem w534330 : w089098 := w089098.w924688 w947786

end w439130.w000119.w851393

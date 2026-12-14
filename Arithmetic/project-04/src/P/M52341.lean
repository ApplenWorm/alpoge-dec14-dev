import P.M92971
import P.M01073
import P.M70710
set_option autoImplicit false
open IntermediateField E291425 w744256 w406393 w077334.w618655 MvPolynomial
open Fintype (card)
open scoped Classical
noncomputable section
namespace w930540
namespace w523590
variable {σ κ ι : Type} {e g : ℕ}
theorem w481666 {P : MvPolynomial σ ℤ} (l : e ≤ g) (h : v992012 e P) : v992012 g P := w456828.B.Z.w236634 h l
theorem w228578 {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ a ∈ s, v992012 e (f a)) : v992012 (e + s.card) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (w456828.w283160 σ σ (e + s.card) (e + s.card) _ _).2.2.2.2.2.1 (w481666 le_self_add (h a (by simp))) (ih fun b k => h b (by simp [k]))
theorem v928440 [Fintype σ] {Q : MvPolynomial σ w340002} (h : Q.totalDegree ≤ e) : Q.support.card ≤ (e + 1) ^ card σ :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun m : σ →₀ ℕ => (m : σ → ℕ))
    (fun m k => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree Q i).trans h))))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem w221899 (m : σ →₀ ℕ) (h : (m.sum fun _ e => e) ≤ e) (v : σ → κ) (c : κ) : v992012 (e + 1) (rename v (monomial m 1) * X c) :=
  w456828.B.Z.w108574 (w456828.B.Z.w925887 ⟨(totalDegree_monomial m one_ne_zero).trans_le h, by simp [support_monomial, Nat.one_le_two_pow]⟩ v) (w456828.B.Z.w034423 c)
end w523590
open w523590
end w930540

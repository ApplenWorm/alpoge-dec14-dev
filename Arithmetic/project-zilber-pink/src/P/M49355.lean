import P.M47801

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w562748 w544844 w067364)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem w600936 (k : ℕ) (τ : ι → ℝ) (x : w056039 ι Unit s → v608917 p)
    (c : w080701.w702044 p) (l : w056039 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ w562748 n k τ l) * x l).coeff j = c ^ (w562748 n k τ l * p ^ j) * (x l).coeff j := by
  rw [w548559.w704070, ← pow_mul]

private theorem w038353 (k : ℕ) (τ : ι → ℝ) (x : w056039 ι Unit s → v608917 p) (c : w080701.w702044 p)
    (a : v174850 (fun _ : w056039 ι Unit s => n)) (r : w080701.w702044 p) :
    ev (w080701.w702044 p) (fun _ : w056039 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ w562748 n k τ l) * x l) (monomial a r) =
      c ^ w544844 p n k τ a * ev (w080701.w702044 p) (fun _ : w056039 ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, w600936, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (w562748 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ w544844 p n k τ a := by
    simp only [w439130.E.w735106.w544844, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem w544448 : w913864 := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, w544844 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [w038353, hsupp a ha]

end w439130.w906888.w735106

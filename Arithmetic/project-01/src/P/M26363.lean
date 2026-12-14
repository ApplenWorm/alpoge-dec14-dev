import P.M47801

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 v356603)

private theorem w859697 {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : w056039 ι Unit s → v608917 p) (hx : (x w568198).coeff 0 = 1) (b : v174850 (fun _ : w056039 ι Unit s => n)) (e : ℕ) :
    ((b + Finsupp.single (v356603 n hn) e).prod fun (i : v973332 (fun _ : w056039 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : v973332 (fun _ : w056039 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := v356603 n hn) (b := e) (pow_zero ((x w568198).coeff 0))
    (h := fun (i : v973332 (fun _ : w056039 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (v356603 (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff (v356603 (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem w038044 : w082398 := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (v356603 n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact w859697 hn x hx a _

end w439130.w906888.w735106

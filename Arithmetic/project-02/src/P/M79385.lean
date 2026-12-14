module
public import P.M44924
public import P.M34407

@[expose] public section

noncomputable section
namespace w387988.w430892.w444178
open MvPolynomial w439130.V.w618655

theorem w561725 {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) {σ : Type} (w : σ → K)
    (hw : ∀ i, w i ∈ L) (P : MvPolynomial σ ℤ) : aeval w P ∈ L := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem L a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hw i)

theorem w902306 {G : ℕ → ℕ} (hG : v074912.v602443 G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} (hτ : Fintype.card τ ≤ g)
    (L : IntermediateField ℚ K) (hyL : ∀ i, y i ∈ L) (D : Derivation ℚ K K)
    (hD : ∀ i, D (y i) ∈ L ∧ w854558 g y (D (y i))) {x : K} (hx : x ∈ L) (hs : w854558 g y x) :
    D x ∈ L ∧ w854558 (G g) y (D x) := by
  let B : w198150 := { K := K, τ := τ, y := y, indep := hy }
  refine ⟨?_, (hG.2.2.2.2.2.2.2.1 : v074912.v687292 G) B g D x ⟨hτ, hτ, fun i => (hD i).2⟩ hs⟩
  obtain ⟨P, -, hP0, hP1⟩ := (hG.2.2.2.2.2.2.1 : v074912.v114827 G) B g x hs
  have w188908 : ∀ o : Option τ, o.elim x y ∈ L := by
    rintro (_ | i)
    · exact hx
    · exact hyL i
  have hchain := w671996.v259204 (D.restrictScalars ℤ) (fun o : Option τ => o.elim x y) P
  rw [show aeval (fun o : Option τ => o.elim x y) P = 0 from hP0, map_zero, Fintype.sum_option] at hchain
  simp only [Derivation.coe_restrictScalars, smul_eq_mul, Option.elim_none, Option.elim_some] at hchain
  have w713276 : aeval (fun o : Option τ => o.elim x y) (pderiv none P) ≠ 0 := hP1
  have w252782 : D x = -(∑ i, aeval (fun o : Option τ => o.elim x y) (pderiv (some i) P) * D (y i)) /
      aeval (fun o : Option τ => o.elim x y) (pderiv none P) := by
    rw [eq_div_iff w713276]
    linear_combination -hchain
  rw [w252782]
  exact div_mem (neg_mem (sum_mem fun i _ => mul_mem (w561725 L _ w188908 _) (hD i).1))
    (w561725 L _ w188908 _)

end w387988.w430892.w444178

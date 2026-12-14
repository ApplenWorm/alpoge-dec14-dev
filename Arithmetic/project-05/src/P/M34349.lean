module
public import P.M84166

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}
  (ω : w352902 ρ) (o : Fin (r + 1)) {ι F : Type} [Fintype ι] [Field F]
  [Algebra k F] {T : Finset ι} {w528699 : ι → MvPolynomial ι ℤ} {x : ι → F}
  (hx : w439130.V.w618655.w991101 T w528699 x)
  {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
  (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
  (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι)
include hx hw0 w738511 hw

omit [Fintype ι] hx hw0 w738511 hw in
private theorem w640265 (p : MvPolynomial (Fin (r + 1)) k) :
    w078076 x w (aeval (fun l => w (w972207 l)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    exact w956822 _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p l hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (w907635 (w972207 l))

theorem w484064 (a : Fin ω.g) (t : T) :
    w078076 x w (w639837 ω o w w972207 a t) := by
  rw [← w531138]
  refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
  · exact w640265 (x := x) (w := w) w972207 _
  · exact w078076.v282541 hx hw0 w738511 hw (w907635 (w972207 l)) t

theorem w372795 {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    w078076 x w (w030988 ω o w w972207 ν I) := by
  let M : Matrix (Fin n) (Fin n) (w787058 x w) := Matrix.of fun i j =>
    ⟨w639837 ω o w w972207 (I i) (ν j), w484064 ω o hx hw0 w738511 hw w972207 (I i) (ν j)⟩
  have h : w030988 ω o w w972207 ν I = (w787058 x w).val M.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h, ← w531138]
  exact SetLike.coe_mem _

theorem w238041 {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (w030988 ω o w w972207 ν I₀) ≠ 0) :
    w078076 x w (w094978 ω o w w972207 ν I₀ I) :=
  (w372795 ω o hx hw0 w738511 hw w972207 ν I).mul
    ((w372795 ω o hx hw0 w738511 hw w972207 ν I₀).v308409 hw0 h₀)

end w387988.w607049

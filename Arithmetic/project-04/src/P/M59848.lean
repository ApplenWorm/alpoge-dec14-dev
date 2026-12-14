module
public import P.M22421
import P.M53852
import P.M20448

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev w457899 (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0}

private theorem w640495 {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply w573381
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, w557112, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance w457899.w121146 (p : ℕ) :
    MulAction SL(2, ℤ) (w457899 p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1, w640495 g a.2⟩
  one_smul a := by
    refine Subtype.ext ?_
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 = a.1
    simp
  mul_smul g h a := by
    refine Subtype.ext ?_
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem w495374 {z : ℂ} {P : Polynomial ℂ} (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ (algebraicClosure ℚ ℂ).toSubfield) (hz : P.eval z = 0) :
    IsAlgebraic ℚ z := by
  have hl : P ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ ℂ) ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  have hi : IsIntegral (algebraicClosure ℚ ℂ) z := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hz]⟩
  exact (isIntegral_trans _ hi).isAlgebraic

variable {p : ℕ} [Fact p.Prime]

theorem w790822 : IsAlgebraic ℚ (w996617 p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [w996617, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private theorem w996909 {x : ℂ} (hx : x ∈ w012249 p) :
    x ∈ (algebraicClosure ℚ ℂ).toSubfield := by
  have hle : w012249 p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [w012249, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 (w790822 (p := p))
  exact hle hx

theorem w894010 (k : Fin 3) (v : Fin 2 → ZMod p) {τ : ℍ}
    (h : IsAlgebraic ℚ (w949631 τ)) : IsAlgebraic ℚ (w709496 k p v τ) := by
  classical
  by_cases w573381 : v = 0
  · rw [w573381, w936095]
    exact isAlgebraic_zero
  let f : w457899 p → ℍ → ℂ := fun w σ => (w258430 k p : ℂ) * w709496 k p w.1 σ
  have w354342 : ∀ w : w457899 p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ w012249 p) ∧
      w899367 p p (f w) β := fun w => w478533.2.2.1 k p w.1 w.2
  have hinv : ∀ (g : SL(2, ℤ)) w σ, f (g • w) (g • σ) = f w σ := by
    intro g w σ
    change (w258430 k p : ℂ) *
      w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec w.1) (g • σ) = _
    rw [w478533.2.1 k p g w.1 σ]
  obtain ⟨P, w022361, hPc, hPe⟩ := w518567 w144604 f p w354342 hinv
    (algebraicClosure ℚ ℂ).toSubfield (fun x hx => w996909 hx) τ
    (mem_algebraicClosure_iff.2 h) ⟨v, w573381⟩
  have hm : (w258430 k p : ℂ) * w709496 k p v τ ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (w495374 w022361 hPc hPe)
  have w713276 : (w258430 k p : ℂ) ≠ 0 := by
    simp [w258430, (Fact.out : p.Prime).ne_zero]
  rw [← inv_mul_cancel_left₀ w713276 (w709496 k p v τ)]
  exact mem_algebraicClosure_iff.1 (mul_mem (inv_mem (natCast_mem _ _)) hm)

end w387988.v622112

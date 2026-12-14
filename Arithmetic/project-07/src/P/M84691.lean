module
public import P.M19468

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma w276025 {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {F : ι → ℕ → E} {s : ι → E}
    (h : ∀ i, HasSum (F i) (s i)) : HasSum (fun m768693 : ℕ × ι => F m768693.2 m768693.1) (∑ i, s i) := by
  have hF : (fun m768693 : ℕ × ι => F m768693.2 m768693.1) = fun m768693 => ∑ i, if m768693.2 = i then F i m768693.1 else 0 := by
    funext m768693
    simp
  rw [hF]
  refine hasSum_sum fun i _ => ?_
  have hinj : Function.Injective (fun m : ℕ => (m, i)) := fun a b hab => (Prod.mk.inj hab).1
  rw [← hinj.hasSum_iff]
  · simpa [Function.comp_def] using h i
  · rintro ⟨m, j⟩ w242643
    have hji : j ≠ i := fun hji => w242643 ⟨m, by simp [hji]⟩
    simp [hji]

private lemma w228260 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w624301 (-Y) X = -w624301 X Y := by
  simp only [w624301, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

private lemma w615299 (hL : w286646) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ X, (if w624301 X ψ = 0 then ZMod.stdAddChar (-w624301 X Y) else 0) =
      (p : ℂ) ^ 3 * (if ∃ k : ZMod p, Y = k • ψ then 1 else 0) := by
  have h := (hL p).2 ψ hψ (-Y)
  have w706694 : (∃ k : ZMod p, -Y = k • ψ) ↔ ∃ k : ZMod p, Y = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [hk, _root_.neg_smul]⟩
  simp only [w228260, w706694] at h
  exact h

variable (p) in
private noncomputable def w972287 : ℍ :=
  UpperHalfPlane.mk (Complex.I * (((√p)⁻¹ : ℝ) : ℂ)) (by
    have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
    simp [this, (Fact.out : p.Prime).pos])

private lemma sqrt_ne_zero' : (√(p : ℝ) : ℂ) ≠ 0 := by
  have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  exact_mod_cast this.ne'

omit [Fact p.Prime] in
private lemma w411293 : (√(p : ℝ) : ℂ) ^ 2 = p := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

private lemma w742917 : ((w972287 p : ℂ)) ^ 2 = -((p : ℂ))⁻¹ := by
  simp only [w972287, UpperHalfPlane.coe_mk, mul_pow, Complex.I_sq, Complex.ofReal_inv, inv_pow,
    w411293]
  ring

private lemma w260269 :
    Function.Periodic.qParam p (w972287 p) = ((exp (-2 * π / (p * √p)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [w972287, UpperHalfPlane.coe_mk]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma w305776 :
    Function.Periodic.qParam p ((ModularGroup.S • w972287 p : ℍ) : ℂ) = ((exp (-2 * π / √p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, UpperHalfPlane.modular_S_smul]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) = (√(p : ℝ) : ℂ) ^ 2 := w411293.symm
  simp only [w972287, UpperHalfPlane.coe_mk]
  push_cast
  rw [hp]
  field_simp

private lemma w574989 (a : ℝ) (m : ℕ) : ((exp a : ℝ) : ℂ) ^ m = ((exp (m * a) : ℝ) : ℂ) := by
  rw [Real.exp_nat_mul, Complex.ofReal_pow]

theorem w427299.w040184 (hL : w286646) {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hG : w427299 G g) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0) :
    Summable (fun w125775 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => ‖(w050344 ψ w125775.2 w125775.1 : ℂ) * g w125775.1 w125775.2‖) ∧
      HasSum (fun w125775 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => (w050344 ψ w125775.2 w125775.1 : ℂ) * g w125775.1 w125775.2) 0 := by
  classical
  obtain ⟨w354342, -, hS⟩ := hG
  have w539582 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / √p) : ℝ) : ℂ) * g m X)
      (G X (ModularGroup.S • w972287 p)) := by
    intro X
    have h := (w354342 X).2 (ModularGroup.S • w972287 p)
    simp only [pow_zero, one_mul, w305776, w574989] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  have w800715 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / (p * √p)) : ℝ) : ℂ) * g m X)
      (G X (w972287 p)) := by
    intro X
    have h := (w354342 X).2 (w972287 p)
    simp only [pow_zero, one_mul, w260269, w574989] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  set s : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun X =>
    (if w624301 X ψ = 0 then G X (ModularGroup.S • w972287 p) else 0) +
      (if ∃ k : ZMod p, X = k • ψ then G X (w972287 p) else 0) with w333378
  have hf : ∀ X, HasSum (fun m : ℕ => (w050344 ψ X m : ℂ) * g m X) (s X) := by
    intro X
    have h := ((w539582 X).mul_left (if w624301 X ψ = 0 then 1 else 0)).add
      ((w800715 X).mul_left (if ∃ k : ZMod p, X = k • ψ then 1 else 0))
    convert h using 1
    · funext m
      simp only [w050344]
      split_ifs <;> push_cast <;> ring
    · simp only [w333378]
      split_ifs <;> simp
  have hsum : ∑ X, s X = 0 := by
    have hX : ∀ X, (if w624301 X ψ = 0 then G X (ModularGroup.S • w972287 p) else 0) =
        ((w972287 p : ℂ)) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
          ∑ Y, (if w624301 X ψ = 0 then ZMod.stdAddChar (-w624301 X Y) else 0) * G Y (w972287 p)) := by
      intro X
      rw [hS]
      split_ifs <;> simp
    simp only [w333378, Finset.sum_add_distrib, hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, w615299 hL hψ, mul_assoc, ← Finset.mul_sum, boole_mul,
      w742917]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · exact (w276025 fun X => (summable_norm_iff.mpr (hf X).summable).hasSum).summable
  · have h := w276025 hf
    rw [hsum] at h
    exact h

end w387988

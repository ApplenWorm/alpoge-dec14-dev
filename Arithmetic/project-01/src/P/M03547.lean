import P.M98669

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216
namespace M
open Polynomial w018216.v568754 Filter Topology Height
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

theorem w118802 (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    (w505077 M i).IsHomogeneous 1 := by
  unfold w505077
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem w543674 (M : Matrix (Fin 2) (Fin 2) K) {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous de) : (MvPolynomial.bind₁ (w505077 M) P).IsHomogeneous de := by
  have := hP.aeval (w505077 M) (w118802 M)
  rwa [one_mul] at this

theorem w385644 (u : GL (Fin 2) K) (f : w247009 K de) (i : Fin 2) :
    (w623709 u f.F f.G i).IsHomogeneous de :=
  ((w543674 _ f.w408736).C_mul _).add ((w543674 _ f.w139859).C_mul _)

theorem w760894 {Ω : Type*} [CommRing Ω] [Algebra K Ω] (M : Matrix (Fin 2) (Fin 2) K)
    (P : MvPolynomial (Fin 2) K) (v : Fin 2 → Ω) :
    MvPolynomial.aeval v (MvPolynomial.bind₁ (w505077 M) P) =
      MvPolynomial.aeval (((algebraMap K Ω).mapMatrix M).mulVec v) P := by
  have hw : (fun i => MvPolynomial.aeval v (w505077 M i)) =
      ((algebraMap K Ω).mapMatrix M).mulVec v := by
    funext i
    simp [w505077, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [MvPolynomial.aeval_bind₁, hw]

theorem w666921 (M : Matrix (Fin 2) (Fin 2) K) (P : MvPolynomial (Fin 2) K)
    (w : Fin 2 → K) :
    MvPolynomial.eval w (MvPolynomial.bind₁ (w505077 M) P) = MvPolynomial.eval (M.mulVec w) P := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) w (w505077 M i)) = M.mulVec w := by
    funext i
    simp [w505077, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change MvPolynomial.eval₂Hom (RingHom.id K) w (MvPolynomial.bind₁ (w505077 M) P) =
    MvPolynomial.eval₂Hom (RingHom.id K) (M.mulVec w) P
  rw [MvPolynomial.eval₂Hom_bind₁, hw]

theorem w034113 (u : GL (Fin 2) K) (f : w247009 K de) (w : Fin 2 → K) (i : Fin 2) :
    MvPolynomial.eval w (w623709 u f.F f.G i) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec
        (f.v089970 (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) i := by
  simp [w623709, w666921, w247009.v089970, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem w000395 (u : GL (Fin 2) K) (f : w247009 K de) (v : Fin 2 → AlgebraicClosure K)
    (i : Fin 2) :
    MvPolynomial.aeval v (w623709 u f.F f.G i) =
      ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K)).mulVec
        ![MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.F,
          MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.G] i := by
  rw [w623709, map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    w760894, w760894]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem w588895 {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z ≠ 0 := by
  intro h0
  apply hz
  rw [← Matrix.one_mulVec z, ← h, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem w469265 {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z 0 ≠ 0 ∨ A.mulVec z 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  apply w588895 A B h z hz
  funext i
  fin_cases i
  · simpa using hc.1
  · simpa using hc.2

theorem w751719 (u : GL (Fin 2) K) (f : w247009 K de) (v : Fin 2 → AlgebraicClosure K)
    (w573381 : v ≠ 0) : MvPolynomial.aeval v (w623709 u f.F f.G 0) ≠ 0 ∨
      MvPolynomial.aeval v (w623709 u f.F f.G 1) ≠ 0 := by
  rw [w000395, w000395]
  apply w469265 _ ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) (by rw [← map_mul, Units.inv_mul, map_one])
  intro h0
  have hw := w588895 ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K))
    (by rw [← map_mul, Units.mul_inv, map_one]) v w573381
  rcases f.w458269 _ hw with h | h
  · exact h (by simpa using congrFun h0 0)
  · exact h (by simpa using congrFun h0 1)

def conj (f : w247009 K de) (u : GL (Fin 2) K) : w247009 K de where
  F := w623709 u f.F f.G 0
  G := w623709 u f.F f.G 1
  w408736 := w385644 u f 0
  w139859 := w385644 u f 1
  w458269 v w573381 := w751719 u f v w573381

theorem w791188 (f : w247009 K de) (u : GL (Fin 2) K) (w : Fin 2 → K) :
    (conj f u).v089970 w = (u : Matrix (Fin 2) (Fin 2) K).mulVec
      (f.v089970 (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) := by
  funext i
  fin_cases i
  · exact w034113 u f w 0
  · exact w034113 u f w 1

theorem w076636 (f : w247009 K de) (u : GL (Fin 2) K) (v : Fin 2 → K) :
    (conj f u).v089970 ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.v089970 v) := by
  rw [w791188, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem w185110 (f : w247009 K de) (u : GL (Fin 2) K) (v : Fin 2 → K) (n : ℕ) :
    (conj f u).v089970^[n] ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.v089970^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, w076636, ← Function.iterate_succ_apply' f.v089970]

theorem w973523 [Infinite K] (f : w247009 K de) (u u' : GL (Fin 2) K) :
    w623709 u' (conj f u).F (conj f u).G = w623709 (u' * u) f.F f.G := by
  funext i
  apply MvPolynomial.funext
  intro w
  rw [w034113 u' (conj f u) w i, w034113 (u' * u) f w i]
  simp only [w791188, Matrix.mulVec_mulVec, mul_inv_rev, Units.val_mul]

section NF
variable [NumberField K]

theorem w802358 (f : w247009 K de) (u : GL (Fin 2) K) : size (conj f u) = size f := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hi : (⨅ w : GL (Fin 2) K, w458449 de (w623709 w (conj f u).F (conj f u).G)) =
      ⨅ w : GL (Fin 2) K, w458449 de (w623709 w f.F f.G) := by
    simp_rw [w973523]
    exact (Equiv.mulRight u).iInf_comp (g := fun w => w458449 de (w623709 w f.F f.G))
  unfold size
  rw [hi]

theorem w993963 (f : w247009 K de) (u : GL (Fin 2) K) :
    v115716 (conj f u) = Module.finrank ℚ K + w458449 de (w623709 u f.F f.G) := by
  have : (![(conj f u).F, (conj f u).G] : Fin 2 → MvPolynomial (Fin 2) K) = w623709 u f.F f.G := by
    funext i; fin_cases i <;> rfl
  unfold v115716
  rw [this]

theorem w089905 (A : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    logHeight (A.mulVec x) ≤ (totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
      logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) + logHeight x :=
  logHeight_linearMap_apply_le (fun p : Fin 2 × Fin 2 => A p.1 p.2) x

theorem w017989 (A B : Matrix (Fin 2) (Fin 2) K) (hBA : B * A = 1) :
    ∃ C : ℝ, ∀ x : Fin 2 → K, |logHeight (A.mulVec x) - logHeight x| ≤ C := by
  refine ⟨(totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
    logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) +
    logHeight (fun p : Fin 2 × Fin 2 => B p.1 p.2), fun x => ?_⟩
  have h1 := w089905 A x
  have h2 := w089905 B (A.mulVec x)
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h2
  have n1 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => A p.1 p.2)
  have w570428 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => B p.1 p.2)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end NF

theorem w251818 (hM3 : v568754.w654583) : v568754.w882884 := by
  intro de hde K _ _ f u
  refine ⟨conj f u, w993963 f u, w802358 f u, fun v => ⟨w076636 f u v, fun w961853 => ?_⟩⟩
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have ht := (hC K f v w961853).1
  obtain ⟨B, hB⟩ := w017989 (u : Matrix (Fin 2) (Fin 2) K)
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (Units.inv_mul u)
  have w625360 : (1 : ℝ) < de := by
    have : 1 < de := by omega
    exact_mod_cast this
  have w462571 : Tendsto (fun n : ℕ => (de : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt w625360
  have h0 : Tendsto (fun n : ℕ =>
      logHeight ((u : Matrix (Fin 2) (Fin 2) K).mulVec (f.v089970^[n] v)) / (de : ℝ) ^ n -
        logHeight (f.v089970^[n] v) / (de : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).div_atTop w462571)
    have hp : (0 : ℝ) < (de : ℝ) ^ n := pow_pos (by linarith) n
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hB _) hp.le
  have h2 := ht.add h0
  rw [add_zero] at h2
  have h3 : Tendsto (fun n : ℕ => logHeight ((conj f u).v089970^[n]
      ((u : Matrix (Fin 2) (Fin 2) K).mulVec v)) / (de : ℝ) ^ n) atTop (𝓝 (w573381 f v)) := by
    refine h2.congr (fun n => ?_)
    rw [w185110]
    ring
  exact h3.limUnder_eq

theorem w309309 : v568754.v132643 → v568754.w654583 → v568754.w882884 := fun _ h => w251818 h

end M
end w018216

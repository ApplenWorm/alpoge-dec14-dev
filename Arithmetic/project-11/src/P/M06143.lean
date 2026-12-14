import P.M49390

section

noncomputable section
namespace w403962.w926509
open w357961 w357961.w560388.w846893 MvPolynomial

section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
def w593802 (v : v973332 (w635352 n)) : ℤ := (p : ℤ) ^ v.1.2

def w423735 : w548559.w560912 (v129527 (w080701.w702044 p) (w635352 n)) where
  F N := (weightedHomogeneousSubmodule (w080701.w702044 p) (w593802 p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (w593802 p n) (1 : v129527 (w080701.w702044 p) (w635352 n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb

theorem w903062 {P : v129527 (w080701.w702044 p) (w635352 n)} {N : ℤ} :
    P ∈ (w423735 p n).F N ↔ IsWeightedHomogeneous (w593802 p n) P N := Iff.rfl

omit [Fact p.Prime] in
theorem w864651 (a : v174850 (w635352 n)) :
    v957260 p 1 a = (Finsupp.weight (w593802 p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [v957260, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [w269440, w593802, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_pow,
    Int.cast_natCast, w635352]
  ring

theorem w907315 {P : v129527 (w080701.w702044 p) (w635352 n)} {N : ℤ}
    (hP : P ∈ (w423735 p n).F N) :
    P ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (w080701.w702044 p) {a | v957260 p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show v957260 p 1 a = _
  rw [w864651, (w903062 p n).1 hP (mem_support_iff.1 ha)]

theorem w498456 (c : w080701.w702044 p) :
    algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n)) c ∈ (w423735 p n).F 0 := by
  rw [w903062, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem w198844 (l : Fin 2) (m : ℕ) :
    w548559.w265716 (w423735 p n) 1 m (w317477 p (w635352 n) (w080701.w702044 p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (w317477 p (w635352 n) (w080701.w702044 p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [w317477, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (w903062 p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (w317477 p (w635352 n) (w080701.w702044 p) l).coeff j = 0 := by
      simp only [w317477, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _

end Grading

section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def w187105 (B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p))) :
    v129527 (w080701.w702044 p) (w635352 n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (w635352 n) :=
  aeval fun v => (w548559.v089970 B (w317477 p (w635352 n) (w080701.w702044 p)) v.1.1).coeff v.1.2

variable {p n}

theorem w300568 (B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p)))
    (v : v973332 (w635352 n)) :
    w187105 p n B (X v) = (w548559.v089970 B (w317477 p (w635352 n) (w080701.w702044 p)) v.1.1).coeff v.1.2 := by
  rw [w187105, aeval_X]

theorem w835328 (l : Fin 2) {j : ℕ} (h : j < n) :
    (w317477 p (w635352 n) (w080701.w702044 p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [w317477, WittVector.coeff_mk]; exact dif_pos h

theorem w712462 (B C : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p))) :
    (w187105 p n B).comp (w187105 p n C) = w187105 p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, w300568, w300568, ← w548559.w240270]
  have w428092 : w187105 p n B ((w548559.v089970 C (w317477 p (w635352 n) (w080701.w702044 p)) v.1.1).coeff v.1.2) =
      (WittVector.map
          (w187105 p n B : v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (w080701.w702044 p) (w635352 n))
        (w548559.v089970 C (w317477 p (w635352 n) (w080701.w702044 p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [w428092, w548559.v252849]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map
          (w187105 p n B : v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (w080701.w702044 p) (w635352 n))
        (w317477 p (w635352 n) (w080701.w702044 p) i)) =
      WittVector.truncate n (w548559.v089970 B (w317477 p (w635352 n) (w080701.w702044 p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
        w835328 i j.2]
    exact w300568 B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n))
      (w548559.w325968 C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem w144433 : w187105 p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p))) =
    AlgHom.id (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [w300568, w548559.v834731, AlgHom.id_apply, w835328 v.1.1 v.2]
  rfl

theorem w881403 {B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p))}
    (hB : IsUnit B.det) :
    Function.Injective (w187105 p n B) := by
  have h : (w187105 p n B⁻¹).comp (w187105 p n B) =
      AlgHom.id (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n)) := by
    rw [w712462, Matrix.mul_nonsing_inv _ hB, w144433]
  exact Function.LeftInverse.injective (g := w187105 p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem w719662 (B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p)))
    (v : v973332 (w635352 n)) :
    (w548559.v089970 B (w317477 p (w635352 n) (w080701.w702044 p)) v.1.1).coeff v.1.2 ∈
      (w423735 p n).F (w593802 p n v) := by
  have h := w548559.w265716.v089970 (w498456 p n) B
    (fun i => w198844 p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem w233956
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p)))
    (a : v174850 (w635352 n)) (c : w080701.w702044 p) :
    IsWeightedHomogeneous (w593802 p n) (w187105 p n B (monomial a c))
      (Finsupp.weight (w593802 p n) a) := by
  have w728137 := IsWeightedHomogeneous.prod a.support
    (fun v => (w548559.v089970 B (w317477 p (w635352 n) (w080701.w702044 p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • w593802 p n v)
    fun v _ => ((w903062 p n).1 (w719662 B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (w593802 p n) c).mul w728137
  rw [zero_add] at h
  rw [w187105, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem w684922 (B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p))) {γ : ℝ}
    {Q : v129527 (w080701.w702044 p) (w635352 n)} (hQ : Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 γ) :
    w187105 p n B Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have w795580 : v957260 p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := w907315 p n
    ((w903062 p n).2 (w233956 B a (Q.coeff a)))
  rwa [← w864651, w795580] at h

theorem w394497 (B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p))) :
    (w187105 p n B).comp
        (ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w317477 p (w635352 n) (w080701.w702044 p) 0)) =
      ev (w080701.w702044 p) (fun _ : Unit => n)
          (fun _ => w548559.v089970 B (w317477 p (w635352 n) (w080701.w702044 p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [w835328 0 w.2]
  exact w300568 B _

theorem w862430 (B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p))) :
    w548559.v089970 B (w317477 p (w635352 n) (w080701.w702044 p)) 0 = w545600 p n (B 0 0) (B 0 1) := by
  simp only [w548559.v089970, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, w548559.w220534, w545600]

theorem w509082 (B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p))) {t : ℝ}
    {Q : v129527 (w080701.w702044 p) (w635352 n)}
    (hQ : Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w317477 p (w635352 n) (w080701.w702044 p) 0) t) :
    w187105 p n B Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n (B 0 0) (B 0 1)) t := by
  have hle : w295227 p (w080701.w702044 p) (w635352 n) n (w317477 p (w635352 n) (w080701.w702044 p) 0) t ≤
      (w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n (B 0 0) (B 0 1)) t).comap
          (w187105 p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (w394497 (n := n) B) P
    rw [AlgHom.comp_apply, w862430] at e
    simpa using e.symm
  exact hle hQ

end Substitution

theorem w329666 : w118175 := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (w080701.w702044 p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨w187105 p n B, w881403 hB, fun γ Q hQ => w684922 B hQ,
    fun t Q hQ => w509082 B hQ⟩

end w403962.w926509

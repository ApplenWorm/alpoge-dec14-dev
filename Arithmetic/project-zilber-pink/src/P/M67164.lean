import Mathlib
import P.M33870
import P.M00242
import P.M01772
import P.M92631

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem w862166 (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) :
    ∃ M' : FractionalIdeal (𝓞 K)⁰ K, M' ≠ 0 ∧ (M' : Set K) = v394382 (M : Set K) := by
  classical
  refine ⟨FractionalIdeal.dual ℤ ℚ M, FractionalIdeal.dual_ne_zero ℤ ℚ hM, ?_⟩
  ext x
  simp only [SetLike.mem_coe, FractionalIdeal.mem_dual hM, v394382, Set.mem_ofPred_eq,
    Algebra.traceForm_apply, RingHom.mem_range, eq_comm (a := (algebraMap ℤ ℚ _))]
  refine forall₂_congr fun a _ ↦ ?_
  simp [mul_comm x a, eq_comm]

private lemma w908000 (t : ℚ) : ‖exp (2 * Real.pi * I * ((t : ℚ) : ℂ))‖ = 1 := by
  have h : (2 * Real.pi * I * ((t : ℚ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

omit [NumberField K] in
private lemma w332677 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    w194233 A x * w194233 A x = 1 := by
  unfold w194233
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  unfold w527396
  split_ifs <;> norm_num

private def w588282 (Λ : Submodule (𝓞 K) K) (u : 𝓞 K) : Λ.toAddSubgroup →+ Λ.toAddSubgroup where
  toFun x := ⟨(u : K) * x, by simpa [Algebra.smul_def] using Λ.smul_mem u x.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

private def w178016 (Λ M : Submodule (𝓞 K) K) (u : 𝓞 K) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) →+
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
  QuotientAddGroup.map _ _ (w588282 Λ u) (by
    intro x hx
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at hx ⊢
    simpa [w588282, Algebra.smul_def] using M.smul_mem u hx)

omit [NumberField K] in
private lemma w719682 (ε : (𝓞 K)ˣ) : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) = 1 := by
  simp

omit [NumberField K] in
private lemma w084766 (ε : (𝓞 K)ˣ) : ((ε : 𝓞 K) : K) * (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
  simp

private def w870532 (Λ M : Submodule (𝓞 K) K) (ε : (𝓞 K)ˣ) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) ≃
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) where
  toFun := w178016 Λ M ε
  invFun := w178016 Λ M ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      simp only [w178016, QuotientAddGroup.map_mk]
      congr 1
      ext
      simp [w588282, ← mul_assoc, w719682]
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      simp only [w178016, QuotientAddGroup.map_mk]
      congr 1
      ext
      simp [w588282, ← mul_assoc, w084766]

private lemma w095621 (Λ M : Submodule (𝓞 K) K) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (b : K) (hb : b ∈ v394382 (M : Set K))
    (x y : Λ.toAddSubgroup)
    (h : (x : Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) = y) :
    w (y : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((y : K) * b) : ℚ) : ℂ)) =
      w (x : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((x : K) * b) : ℚ) : ℂ)) := by
  have hm : ((y : K) - x) ∈ M := by
    have h' := (QuotientAddGroup.eq).1 h
    rw [AddSubgroup.mem_addSubgroupOf] at h'
    simpa [neg_add_eq_sub] using h'
  obtain ⟨z, hz⟩ := hb _ hm
  have hy : (y : K) = x + ((y : K) - x) := by ring
  have hx : (x : K) ∈ Λ := x.2
  have w134867 : exp (2 * Real.pi * I * ((z : ℤ) : ℂ)) = 1 := by
    rw [show 2 * Real.pi * I * ((z : ℤ) : ℂ) = (z : ℂ) * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I z
  rw [hy, hper _ hx _ hm, add_mul, map_add, hz]
  push_cast
  rw [mul_add, Complex.exp_add, w134867, mul_one]

theorem w105089 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (b : K) :
    ‖w195822 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := by
  classical
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  unfold w195822
  rcases finite_or_infinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    with hfin | hinf
  · have := Fintype.ofFinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, norm_mul, norm_inv, Complex.norm_natCast]
    have hc : (0 : ℝ) < Fintype.card ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
        (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup) := by
      exact_mod_cast Fintype.card_pos
    calc _ ≤ (Fintype.card ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
            (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
              (Λ : Submodule (𝓞 K) K).toAddSubgroup) : ℝ)⁻¹ * ∑ _r, B := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
          rw [norm_mul, w908000, mul_one]
          exact hw _
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  · simp [Nat.card_eq_zero_of_infinite, hB]

theorem w808756 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (w155203 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * w194233 A ((ε : 𝓞 K) : K) = w a)
    (ε : (𝓞 K)ˣ) (b : K) (hb : b ∈ v394382 (M : Set K)) :
    w195822 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
        ((ε : K) * b) * w194233 A ((ε : 𝓞 K) : K) =
      w195822 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b := by
  classical
  unfold w195822
  rcases finite_or_infinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    with hfin | hinf
  · have := Fintype.ofFinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    simp only [finsum_eq_sum_of_fintype]
    conv_rhs => rw [← (w870532 (Λ : Submodule (𝓞 K) K) (M : Submodule (𝓞 K) K) ε).sum_comp]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h : ((w588282 (Λ : Submodule (𝓞 K) K) (ε : 𝓞 K) (Quotient.out r) :
        (Λ : Submodule (𝓞 K) K).toAddSubgroup) :
          (Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
            (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
              (Λ : Submodule (𝓞 K) K).toAddSubgroup) =
        (Quotient.out (w870532 (Λ : Submodule (𝓞 K) K) (M : Submodule (𝓞 K) K) ε r) :
          (Λ : Submodule (𝓞 K) K).toAddSubgroup) := by
      rw [QuotientAddGroup.out_eq']
      conv_rhs => rw [← QuotientAddGroup.out_eq' r]
      rfl
    rw [w095621 (Λ : Submodule (𝓞 K) K) (M : Submodule (𝓞 K) K) w hper b hb _ _ h]
    have hs := w332677 A ((ε : 𝓞 K) : K)
    have hw' : w (((ε : 𝓞 K) : K) * ((Quotient.out r : (Λ : Submodule (𝓞 K) K).toAddSubgroup) : K)) =
        w ((Quotient.out r : (Λ : Submodule (𝓞 K) K).toAddSubgroup) : K) * w194233 A ((ε : 𝓞 K) : K) := by
      rw [← hunit ε ((Quotient.out r : (Λ : Submodule (𝓞 K) K).toAddSubgroup) : K), mul_assoc, hs,
        mul_one]
    simp only [w588282, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hw', show ∀ c x : K, c * x * b = x * (c * b) from fun c x ↦ by ring]
    ring
  · simp [Nat.card_eq_zero_of_infinite]

end w838313

end v648205

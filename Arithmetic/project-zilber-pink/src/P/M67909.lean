import Mathlib
import P.M90807
import P.M55562

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.w849443.w463198

open UpperHalfPlane ModularForm w099071.J.w803165
open scoped MatrixGroups Pointwise

noncomputable section

def v345744 (N : ℕ) (γ : SL(2, ℤ)) : ZMod N × ZMod N :=
  (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod N), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod N))

theorem w600759 (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by
  ext i j
  rfl

theorem w333740 (n : ℕ) (δ : SL(2, ℤ))
    (h : ((n + 1 : ℕ) : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ w892023 n := by
  obtain ⟨c, hc⟩ := h
  have w557112 : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.2
  rw [Matrix.det_fin_two, hc] at w557112
  let δ' : SL(2, ℤ) := ⟨!![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      ((n + 1 : ℕ) : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1],
    by rw [Matrix.det_fin_two_of]; linear_combination w557112⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  refine ⟨δ', ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, w600759, w600759, w056549]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [δ', Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring

theorem w363355 (n : ℕ) (γ γ' : SL(2, ℤ)) (h : v345744 (n + 1) γ = v345744 (n + 1) γ') :
    w327753 n γ = w327753 n γ' := by
  unfold w327753
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul]
  apply w333740
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [v345744, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [← h1, ← h2]
  ring

theorem w640614 (n : ℕ) : Nat.card (w161096 n) ≤ (n + 1) ^ 2 := by
  have hinj : Function.Injective
      (fun q : w161096 n => v345744 (n + 1) (Classical.choose (rep n q))) := by
    intro q q' hq
    calc q = w327753 n (Classical.choose (rep n q)) := Classical.choose_spec (rep n q)
      _ = w327753 n (Classical.choose (rep n q')) := w363355 n _ _ hq
      _ = q' := (Classical.choose_spec (rep n q')).symm
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_zmod] at h
  rw [sq]
  exact h

theorem w810829 (a b : ℂ) (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C a - Polynomial.C b * Polynomial.X).leadingCoeff = -b := by
  have e : Polynomial.C a - Polynomial.C b * Polynomial.X =
      Polynomial.C (-b) * Polynomial.X + Polynomial.C a := by
    rw [Polynomial.C_neg]; ring
  rw [e]
  exact ⟨Polynomial.natDegree_linear (neg_ne_zero.mpr hb),
    Polynomial.leadingCoeff_linear (neg_ne_zero.mpr hb)⟩

theorem w501083 (n : ℕ) (q : w161096 n) (τ : ℍ) : w814766 w084094 n q τ ≠ 0 := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [w772444, w073848]
  exact mul_ne_zero (w746152 n γ τ) (discriminant_ne_zero _)

theorem w970230 (n : ℕ) (τ : ℍ) : (w352140 n τ).coeff (Nat.card (w161096 n)) ≠ 0 := by
  let _ := Fintype.ofFinite (w161096 n)
  have hd : ∀ q : w161096 n, (Polynomial.C (w814766 w209888 n q τ) - Polynomial.C (w814766 w084094 n q τ) *
      Polynomial.X).natDegree = 1 ∧ (Polynomial.C (w814766 w209888 n q τ) - Polynomial.C (w814766 w084094 n q τ) *
      Polynomial.X).leadingCoeff = -w814766 w084094 n q τ := fun q => w810829 _ _ (w501083 n q τ)
  have w713276 : ∀ q ∈ (Finset.univ : Finset (w161096 n)), (Polynomial.C (w814766 w209888 n q τ) -
      Polynomial.C (w814766 w084094 n q τ) * Polynomial.X) ≠ 0 := by
    intro q _ h0
    have := (hd q).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact zero_ne_one this
  have w795580 : (w352140 n τ).natDegree = Nat.card (w161096 n) := by
    rw [w352140, Polynomial.natDegree_prod _ _ w713276, Nat.card_eq_fintype_card]
    simp [fun q => (hd q).1]
  rw [← w795580, Polynomial.coeff_natDegree, w352140, Polynomial.leadingCoeff_prod,
    Finset.prod_ne_zero_iff]
  intro q _
  rw [(hd q).2]
  exact neg_ne_zero.mpr (w501083 n q τ)

theorem w139847 (n : ℕ) (τ : ℍ) (i : ℕ) :
    ((w389865 n).coeff i).eval (w099071.w796585 τ) =
      (w352140 n τ).coeff i * (discriminant τ ^ Nat.card (w161096 n))⁻¹ := by
  have e : (w389865 n).map (Polynomial.evalRingHom (w099071.w796585 τ)) =
      w352140 n τ * Polynomial.C (discriminant τ ^ Nat.card (w161096 n))⁻¹ := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.map_evalRingHom_eval, w696879, Polynomial.eval_mul, Polynomial.eval_C,
      div_eq_mul_inv]
  have := congrArg (fun p => Polynomial.coeff p i) e
  simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_mul_C] at this
  exact this

theorem w919518 (x : ℂ) : ∃ τ : ℍ, w099071.w796585 τ = x := w099071.J.w124687 x

theorem w241791 (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (w389865 n).coeff (Nat.card (w161096 n)) = Polynomial.C c := by
  set p := (w389865 n).coeff (Nat.card (w161096 n))
  have w432456 : ∀ x : ℂ, p.eval x ≠ 0 := by
    intro x
    obtain ⟨τ, rfl⟩ := w919518 x
    rw [w139847]
    exact mul_ne_zero (w970230 n τ) (inv_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ)))
  have h0 : p.natDegree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree (fun h' => by rw [h'] at h; exact h rfl)]
      exact_mod_cast h)
    exact w432456 z (by rw [Polynomial.IsRoot.def] at hz; exact hz)
  refine ⟨p.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  intro hc
  apply w432456 0
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.eval_C]

theorem w378606 (n : ℕ) : (w389865 n).natDegree ≤ Nat.card (w161096 n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply Polynomial.funext
  intro x
  obtain ⟨τ, rfl⟩ := w919518 x
  rw [w139847, Polynomial.eval_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (w225482 n τ) (by exact_mod_cast hi)),
    zero_mul]

theorem w914279 (n i : ℕ) : ((w389865 n).coeff i).natDegree ≤ Nat.card (w161096 n) := by
  rw [w389865, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  exact (Classical.choose_spec (w694734 _ (v896959 n k))).1

theorem w273223 (n : ℕ) (x y : ℂ) :
    Polynomial.evalEval x y (w389865 n) = 0 ↔ w099071.w528275 (n + 1) x y := by
  have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (w161096 n) ≠ 0 :=
    fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := w099071.J.w124687 x
    rw [w696879, div_eq_zero_iff, or_iff_left (hΔ τ), w876589] at h
    obtain ⟨γ, hγ⟩ := h
    refine ⟨γ⁻¹ • τ, w011638 n • (γ⁻¹ • τ), ?_, ?_, hγ.symm⟩
    · exact w282649 n _
    · exact ((w099071.J.w789446.w076011 γ⁻¹ τ).1).symm
  · rintro ⟨σ, σ', hσ', rfl, rfl⟩
    rw [w696879, div_eq_zero_iff, or_iff_left (hΔ σ), w876589]
    refine ⟨1, ?_⟩
    have h1 : w011638 n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
      apply UpperHalfPlane.ext
      rw [inv_one, one_smul, w282649, hσ']
    rw [h1]

theorem w944428 : w211692.w849443.v998734 := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c, hc0, hc⟩ := w241791 n
  have w795580 : (w389865 n).natDegree = Nat.card (w161096 n) := by
    refine le_antisymm (w378606 n) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hc]
    exact Polynomial.C_ne_zero.mpr hc0
  refine ⟨Nat.card (w161096 n), w389865 n * Polynomial.C (Polynomial.C c⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.card (w161096 n) ≤ (n + 1) ^ 2 := w640614 n
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, w795580, hc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (w378606 n)
  · intro i
    rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (w914279 n i)
  · intro x y
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C,
      mul_eq_zero, or_iff_left (inv_ne_zero hc0)]
    exact w273223 n x y

end

end w211692.w849443.w463198

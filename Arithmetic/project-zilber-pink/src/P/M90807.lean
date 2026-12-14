import Mathlib
import P.M37629
import P.M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.J.w803165

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups Pointwise

noncomputable section


theorem w486732 (n : ℕ) : (PowerSeries.coeff 0) (qExpansion 1 ⇑(E₄.pow n)) = 1 := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_zero_eq_constantCoeff,
    map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, one_pow]

theorem w694734 : ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ,
    P.natDegree ≤ m ∧ ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (w099071.w796585 τ) := by
  intro m
  induction m with
  | zero =>
    intro f
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (b := 0) (by simp) f)
    refine ⟨Polynomial.C c, by simp, fun τ => ?_⟩
    have h := congrFun hc τ
    simp only [coe_mcast, Function.const_apply] at h
    simp [h]
  | succ m ih =>
    intro f
    set c := (PowerSeries.coeff 0) (qExpansion 1 ⇑f) with hc
    let E : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (m + 1)))
    have w131366 : ⇑E = ⇑(E₄.pow (3 * (m + 1))) := coe_mcast _ _
    let g : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) := f - c • E
    have hg0 : (PowerSeries.coeff 0) (qExpansion 1 ⇑g) = 0 := by
      have h1 : ⇑g = ⇑f - ⇑(c • E) := rfl
      rw [h1, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • E),
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E,
        map_sub, PowerSeries.coeff_smul, w131366, w486732, smul_eq_mul, mul_one, ← hc, sub_self]
    let g' := CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)
    let h' : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) g'
    obtain ⟨P', w795580, hP'⟩ := ih h'
    refine ⟨Polynomial.C c * Polynomial.X ^ (m + 1) + P', ?_, fun τ => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (w795580.trans (Nat.le_succ m)))
      exact Polynomial.natDegree_C_mul_X_pow_le c (m + 1)
    · have hgt : g τ = discriminant τ * h' τ := by
        rw [show h' τ = g' τ from congrFun (coe_mcast _ _) τ,
          ModularForm.discriminant_mul_discriminantEquiv_apply, ModularForm.toCuspForm_apply]
      have hf : f τ = g τ + c * E τ := by
        show f τ = (f τ - c * E τ) + c * E τ
        ring
      have hE : E τ = (w099071.w796585 τ * discriminant τ) ^ (m + 1) := by
        rw [w131366, ModularForm.coe_pow, Pi.pow_apply, w099071.w800653, ← pow_mul]
      rw [hf, hgt, hP' τ, hE]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring


def w045403 (n : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![((n + 1 : ℕ) : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of]; positivity)

def w011638 (n : ℕ) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (w045403 n)

theorem w056549 (n : ℕ) : (w011638 n : Matrix (Fin 2) (Fin 2) ℝ) = !![((n + 1 : ℕ) : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w011638, w045403, Matrix.GeneralLinearGroup.map]

theorem w296144 (n : ℕ) : ((w011638 n).det : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, w056549, Matrix.det_fin_two_of]; ring

theorem w618003 (n : ℕ) : 0 < ((w011638 n).det : ℝ) := by
  rw [w296144]; positivity

instance v578396 (n : ℕ) : (ConjAct.toConjAct (w011638 n)⁻¹ • 𝒮ℒ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj 𝒮ℒ (w045403 n)⁻¹
  rwa [map_inv] at h

theorem w282649 (n : ℕ) (w : ℍ) : ((w011638 n • w : ℍ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (w : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (w618003 n)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, w056549]

theorem w502156 (n : ℕ) (z : ℂ) : UpperHalfPlane.σ (w011638 n) z = z := by
  have h := w618003 n
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [UpperHalfPlane.σ, h]

theorem w888716 (n : ℕ) (w : ℂ) : UpperHalfPlane.denom (w011638 n) w = 1 := by
  simp [UpperHalfPlane.denom, w056549]

def w871030 (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ 11 * UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ ^ (-12 : ℤ)

theorem w000773 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    quotientFunc (ModularForm.translate f (w011638 n))
        (⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧ :
          𝒮ℒ ⧸ (ConjAct.toConjAct (w011638 n)⁻¹ • 𝒮ℒ).subgroupOf 𝒮ℒ) τ =
      ((⇑f ∣[(12 : ℤ)] w011638 n) ∣[(12 : ℤ)] γ⁻¹) τ := by
  rw [quotientFunc_mk, ModularForm.coe_translate]
  show ((⇑f ∣[(12 : ℤ)] w011638 n) ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹) τ = _
  rw [← map_inv]
  rfl

theorem w635900 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    ((⇑f ∣[(12 : ℤ)] w011638 n) ∣[(12 : ℤ)] γ⁻¹) τ =
      w871030 n γ τ * f (w011638 n • (γ⁻¹ • τ)) := by
  rw [ModularForm.SL_slash_apply, ModularForm.slash_apply, w502156, w888716, w296144, w871030]
  have h : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_pos (by positivity)
  rw [h]
  norm_num
  ring

theorem w746152 (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : w871030 n γ τ ≠ 0 := by
  unfold w871030
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

abbrev w892023 (n : ℕ) : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct (w011638 n)⁻¹ • 𝒮ℒ

abbrev w161096 (n : ℕ) : Type := 𝒮ℒ ⧸ (w892023 n).subgroupOf 𝒮ℒ

def w209888 : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

def w084094 : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

def w710034 (y : ℂ) : ModularForm 𝒮ℒ 12 := w209888 - y • w084094

theorem w422598 (w : ℍ) : w209888 w = E₄ w ^ 3 := by
  have h : ⇑w209888 = ⇑(E₄.pow 3) := ModularForm.coe_mcast _ _
  rw [h, ModularForm.coe_pow, Pi.pow_apply]

theorem w073848 (w : ℍ) : w084094 w = discriminant w := rfl

theorem w758851 (y : ℂ) (w : ℍ) : w710034 y w = discriminant w * (w099071.w796585 w - y) := by
  have h1 : w710034 y w = w209888 w - y * w084094 w := rfl
  rw [h1, w422598, w073848, ← w099071.w800653]
  ring

def w814766 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ) (q : w161096 n)
    (τ : ℍ) : ℂ :=
  quotientFunc (ModularForm.translate f (w011638 n)) q τ

def w327753 (n : ℕ) (γ : SL(2, ℤ)) : w161096 n :=
  ⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧

theorem rep (n : ℕ) (q : w161096 n) : ∃ γ : SL(2, ℤ), q = w327753 n γ := by
  induction q using Quotient.inductionOn with
  | h h =>
    obtain ⟨_, ⟨γ, rfl⟩⟩ := h
    exact ⟨γ, rfl⟩

theorem w772444 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    w814766 f n (w327753 n γ) τ = w871030 n γ τ * f (w011638 n • (γ⁻¹ • τ)) := by
  unfold w814766 w327753
  rw [w000773, w635900]

theorem w091146 (n : ℕ) (y : ℂ) (q : w161096 n) (τ : ℍ) :
    w814766 (w710034 y) n q τ = w814766 w209888 n q τ - y * w814766 w084094 n q τ := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [w772444, w772444, w772444, w758851, w422598, w073848, ← w099071.w800653]
  ring

def w352140 (n : ℕ) (τ : ℍ) : Polynomial ℂ :=
  letI := Fintype.ofFinite (w161096 n)
  ∏ q : w161096 n, (Polynomial.C (w814766 w209888 n q τ) - Polynomial.C (w814766 w084094 n q τ) * Polynomial.X)

theorem w381265 (n : ℕ) (y : ℂ) (τ : ℍ) :
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (w710034 y) (w011638 n))) τ = (w352140 n τ).eval y := by
  let _ := Fintype.ofFinite (w161096 n)
  rw [ModularForm.coe_norm, Finset.prod_apply, w352140, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := w091146 n y q τ
  unfold w814766 at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, w814766]
  ring

theorem w225482 (n : ℕ) (τ : ℍ) : (w352140 n τ).natDegree ≤ Nat.card (w161096 n) := by
  let _ := Fintype.ofFinite (w161096 n)
  rw [Nat.card_eq_fintype_card, w352140]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _q : w161096 n, 1 := Finset.sum_le_sum fun q _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    _ = Fintype.card (w161096 n) := by simp

theorem w860574 (n : ℕ) (y : ℂ) (q : w161096 n) (τ : ℍ) :
    (Polynomial.C (w814766 w209888 n q τ) - Polynomial.C (w814766 w084094 n q τ) * Polynomial.X).eval y =
      w814766 (w710034 y) n q τ := by
  rw [w091146]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem w876589 (n : ℕ) (τ : ℍ) (y : ℂ) :
    (w352140 n τ).eval y = 0 ↔ ∃ γ : SL(2, ℤ), w099071.w796585 (w011638 n • (γ⁻¹ • τ)) = y := by
  let _ := Fintype.ofFinite (w161096 n)
  rw [w352140, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, -, hq⟩
    obtain ⟨γ, rfl⟩ := rep n q
    rw [w860574, w772444, w758851] at hq
    refine ⟨γ, ?_⟩
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (w746152 n γ τ)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (discriminant_ne_zero _)
      · exact sub_eq_zero.mp h
  · rintro ⟨γ, hγ⟩
    refine ⟨w327753 n γ, Finset.mem_univ _, ?_⟩
    rw [w860574, w772444, w758851, hγ, sub_self, mul_zero, mul_zero]

theorem w037497 (n : ℕ) (τ : ℍ) : w352140 n τ ≠ 0 := by
  let _ := Fintype.ofFinite (w161096 n)
  rw [w352140, Finset.prod_ne_zero_iff]
  intro q _ h
  obtain ⟨γ, rfl⟩ := rep n q
  have h1 : (Polynomial.C (w814766 w209888 n (w327753 n γ) τ) -
      Polynomial.C (w814766 w084094 n (w327753 n γ) τ) * Polynomial.X).coeff 1 =
        -w814766 w084094 n (w327753 n γ) τ := by simp
  rw [h, Polynomial.coeff_zero, w772444, w073848] at h1
  exact mul_ne_zero (w746152 n γ τ) (discriminant_ne_zero _) (neg_eq_zero.mp h1.symm)

def v896959 (n : ℕ) (y : ℂ) : ModularForm 𝒮ℒ ((12 * Nat.card (w161096 n) : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring)
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (w710034 y) (w011638 n)))

def w313887 (n k : ℕ) : Polynomial ℂ := Classical.choose (w694734 _ (v896959 n k))

theorem w532362 (n k : ℕ) (τ : ℍ) :
    (w352140 n τ).eval (k : ℂ) = discriminant τ ^ Nat.card (w161096 n) * (w313887 n k).eval (w099071.w796585 τ) := by
  rw [← w381265]
  have h := (Classical.choose_spec (w694734 _ (v896959 n k))).2 τ
  rw [show v896959 n k τ = _ from congrFun (ModularForm.coe_mcast _ _) τ] at h
  exact h

def w389865 (n : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ Finset.range (Nat.card (w161096 n) + 1),
    Polynomial.C (w313887 n k) *
      (Lagrange.basis (Finset.range (Nat.card (w161096 n) + 1)) (fun i : ℕ => (i : ℂ)) k).map
        Polynomial.C

theorem w696879 (n : ℕ) (τ : ℍ) (y : ℂ) :
    Polynomial.evalEval (w099071.w796585 τ) y (w389865 n) =
      (w352140 n τ).eval y / discriminant τ ^ Nat.card (w161096 n) := by
  have hΔ : discriminant τ ^ Nat.card (w161096 n) ≠ 0 := pow_ne_zero _ (discriminant_ne_zero τ)
  set R := w352140 n τ * Polynomial.C (discriminant τ ^ Nat.card (w161096 n))⁻¹ with hR
  have w795580 : R.degree < ((Finset.range (Nat.card (w161096 n) + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (Polynomial.degree_le_natDegree)
      Polynomial.degree_C_le) ?_
    rw [add_zero]
    exact_mod_cast Nat.lt_succ_of_le (w225482 n τ)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (Nat.card (w161096 n) + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hL := Lagrange.eq_interpolate hinj w795580
  have w573381 : (fun i : ℕ => R.eval (i : ℂ)) = fun i => (w313887 n i).eval (w099071.w796585 τ) := by
    funext i
    rw [hR, Polynomial.eval_mul, Polynomial.eval_C, w532362]
    field_simp
  rw [w573381] at hL
  have h2 : Polynomial.evalEval (w099071.w796585 τ) y (w389865 n) =
      (Lagrange.interpolate (Finset.range (Nat.card (w161096 n) + 1)) (fun i : ℕ => (i : ℂ))
        fun i => (w313887 n i).eval (w099071.w796585 τ)).eval y := by
    rw [Lagrange.interpolate_apply, w389865, Polynomial.eval_finsetSum, Polynomial.evalEval,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_map]
  rw [h2, ← hL, hR, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]

theorem w765242 : w099071.J.w108132 := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨w389865 n, ?_, fun x y => ?_⟩
  · intro h0
    apply w037497 n UpperHalfPlane.I
    refine Polynomial.funext fun y => ?_
    have h := w696879 n UpperHalfPlane.I y
    rw [h0] at h
    simp only [Polynomial.evalEval, Polynomial.eval_zero] at h
    rw [Polynomial.eval_zero]
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (pow_ne_zero _ (discriminant_ne_zero _))
  · have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (w161096 n) ≠ 0 :=
      fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
    constructor
    · intro h
      obtain ⟨τ, rfl⟩ := w099071.J.w124687 x
      rw [w696879, div_eq_zero_iff, or_iff_left (hΔ τ), w876589] at h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ⁻¹ • τ, w011638 n • (γ⁻¹ • τ), w282649 n _, ?_, hγ.symm⟩
      exact ((w099071.J.w789446.w076011 γ⁻¹ τ).1).symm
    · rintro ⟨σ, σ', hσ', rfl, rfl⟩
      rw [w696879, div_eq_zero_iff, or_iff_left (hΔ σ), w876589]
      refine ⟨1, ?_⟩
      have h1 : w011638 n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
        apply UpperHalfPlane.ext
        rw [inv_one, one_smul, w282649, hσ']
      rw [h1]

end

end w099071.J.w803165

namespace w099071.J

theorem w791667 : w099071.J.w181868 := w803165.w694734

theorem w697772 : w099071.J.w108132 := w803165.w765242

theorem w476335 : w099071.J.w507425 := ⟨w791667, w697772⟩

end w099071.J

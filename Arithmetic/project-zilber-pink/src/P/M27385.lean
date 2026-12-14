import Mathlib
import P.M52385

set_option autoImplicit false
namespace w810138

open Matrix Complex
open scoped ComplexOrder

section w597018

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
private theorem w989264 {A : Matrix n n ℝ} :
    (A.map ofReal).PosDef ↔ A.PosDef := by
  have w600809 : Function.Semiconj (ofReal : ℝ → ℂ) star star := fun r => by simp
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · have h1 := h.isHermitian
      unfold IsHermitian at h1 ⊢
      rw [← conjTranspose_map _ w600809] at h1
      exact Matrix.map_injective ofReal_injective h1
    · intro x hx
      have hx' : (fun i => (x i : ℂ)) ≠ 0 := fun h0 => hx (funext fun i => by
        simpa using congrFun h0 i)
      have := h.dotProduct_mulVec_pos hx'
      have e : star (fun i => (x i : ℂ)) ⬝ᵥ (A.map ofReal *ᵥ fun i => (x i : ℂ)) =
          ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
        simp [dotProduct, mulVec]
      rw [e] at this
      simpa using this
  · intro h
    have hA : 0 ≤ A := by
      rw [Matrix.nonneg_iff_posSemidef]; exact h.posSemidef
    have w962639 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
    have w873088 : (CFC.sqrt A)ᴴ = CFC.sqrt A := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
    have w428092 : A.map ofReal = ((CFC.sqrt A).map ofReal)ᴴ * (CFC.sqrt A).map ofReal := by
      rw [← conjTranspose_map _ w600809, w873088]
      conv_lhs => rw [← w962639]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    have w790116 : (A.map ofReal).PosSemidef := by
      rw [w428092]; exact posSemidef_conjTranspose_mul_self _
    rw [w790116.posDef_iff_det_ne_zero]
    have : (A.map ofReal).det = ((A.det : ℝ) : ℂ) := by
      exact (RingHom.map_det Complex.ofRealHom A).symm
    rw [this, ofReal_ne_zero]
    exact h.det_pos.ne'

omit [DecidableEq n] in
private theorem w014102 {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ}
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  have hc : Continuous fun p : X × (n → ℂ) => (star p.2 ⬝ᵥ (f p.1 *ᵥ p.2)).re := by
    fun_prop
  rw [isOpen_iff_eventually]
  intro x₀ hx₀
  have hK : IsCompact (Metric.sphere (0 : n → ℂ) 1) := isCompact_sphere 0 1
  have w000881 : ∀ᶠ x in nhds x₀, ∀ v ∈ Metric.sphere (0 : n → ℂ) 1,
      0 < (star v ⬝ᵥ (f x *ᵥ v)).re := by
    refine hK.eventually_forall_of_forall_eventually fun v w573381 => ?_
    have w961853 : v ≠ 0 := by
      rintro rfl
      simp at w573381
    have hpos : 0 < (star v ⬝ᵥ (f x₀ *ᵥ v)).re :=
      (Complex.pos_iff.mp (hx₀.dotProduct_mulVec_pos w961853)).1
    exact continuousAt_const.eventually_lt hc.continuousAt hpos
  refine w000881.mono fun x hx => posDef_iff_dotProduct_mulVec.mpr ⟨hH x, fun v w573381 => ?_⟩
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr w573381
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hr.ne']
  have h1 := hx _ hw
  rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at h1
  have w795422 : 0 < (star v ⬝ᵥ (f x *ᵥ v)).re := pos_of_mul_pos_right h1 (by positivity)
  refine Complex.pos_iff.mpr ⟨w795422, ?_⟩
  have w588651 := (hH x).im_star_dotProduct_mulVec_self v
  simpa using w588651.symm

omit [DecidableEq n] in
private theorem w250750 (z : Matrix n n ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ (zᴴ *ᵥ w) = star (z *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

private theorem w914191 {z P : Matrix n n ℂ} (hP : P.PosDef)
    (h : ∀ v, z *ᵥ v = 0 → star v ⬝ᵥ (P *ᵥ v) = 0) : IsUnit z := by
  refine mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
  by_contra w713276
  have hz : z *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos := hP.dotProduct_mulVec_pos (sub_ne_zero.mpr w713276)
  rw [h _ hz] at hpos
  exact lt_irrefl _ hpos

omit [Fintype n] [DecidableEq n] in
private theorem w021576 {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hA.apply i j]

private theorem w638337 {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (A⁻¹).map ofReal * A.map ofReal = 1 ∧ A.map ofReal * (A⁻¹).map ofReal = 1 := by
  constructor
  · have e : (A⁻¹ * A).map ofReal = (A⁻¹).map ofReal * A.map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, nonsing_inv_mul A hA]
    simp
  · have e : (A * A⁻¹).map ofReal = A.map ofReal * (A⁻¹).map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, mul_nonsing_inv A hA]
    simp

end w597018

variable {g : ℕ}

private theorem w096956 (τ : w300491 g) : τ - w199037 τ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [w199037, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.sub_conj]
  push_cast
  ring

private theorem w344403 {τ : w300491 g} (hτ : τ.IsSymm) : τᴴ = w199037 τ := by
  ext i j
  simp [w199037, conjTranspose_apply, hτ.apply i j]

private theorem w509734 {τ : w300491 g} (hτ : τ.IsSymm) : (w199037 τ).IsSymm := by
  ext i j
  simp [w199037, hτ.apply i j]

private theorem w892780 {τ : w300491 g} (hτ : τ.IsSymm) : (w199037 τ)ᴴ = τ := by
  ext i j
  simp [w199037, conjTranspose_apply, hτ.apply i j]

private theorem w158618 {τ : w300491 g} (hτ : τ.IsSymm) : (τ.map im).IsSymm := by
  ext i j
  simp [hτ.apply i j]

private theorem w083140 {τ₀ : w300491 g} (h₀ : τ₀ ∈ w499241 g) :
    (τ₀ - w199037 τ₀)⁻¹ = (-(I / 2)) • ((τ₀.map im)⁻¹).map ofReal := by
  have w557112 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  rw [w096956]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, (w638337 w557112).1]
  have hI : -(I / 2) * (2 * I) = 1 := by
    rw [show -(I / 2) * (2 * I) = -(I * I) by ring, I_mul_I, neg_neg]
  rw [hI, one_smul]

private theorem w867623 {τ₀ : w300491 g} (h₀ : τ₀ ∈ w499241 g) (s : w300491 g) :
    (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s =
      (I / 2) • (((τ₀ - w199037 τ₀)⁻¹ + s) - ((τ₀ - w199037 τ₀)⁻¹ + s)ᴴ) -
        ((τ₀ - w199037 τ₀)⁻¹ + s)ᴴ * (τ₀.map im).map ofReal * ((τ₀ - w199037 τ₀)⁻¹ + s) := by
  have w557112 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  have hinv := w638337 w557112
  have w760975 : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    w021576 (w158618 h₀.1).inv
  have hleft : ∀ M : w300491 g, ((τ₀.map im)⁻¹).map ofReal * ((τ₀.map im).map ofReal * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul]
  rw [w083140 h₀]
  simp only [conjTranspose_add, conjTranspose_smul, w760975, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hinv.2, Matrix.mul_one, hleft]
  simp only [star_neg, star_div₀, star_def, conj_I, map_ofNat]
  match_scalars <;> first
    | ring1
    | (ring_nf; simp [I_sq]; ring1)

private theorem w759753 {τ₀ τ : w300491 g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm) :
    (τ.map im).map ofReal + (τ₀.map im).map ofReal =
      (I / 2) • ((τ - w199037 τ₀)ᴴ - (τ - w199037 τ₀)) := by
  rw [conjTranspose_sub, w344403 hτ, w892780 h₀]
  have e : w199037 τ - τ₀ - (τ - w199037 τ₀) = -((τ - w199037 τ) + (τ₀ - w199037 τ₀)) := by abel
  rw [e, w096956, w096956, ← smul_add, smul_neg, smul_smul]
  have hI : I / 2 * (2 * I) = -1 := by
    rw [show I / 2 * (2 * I) = I * I by ring, I_mul_I]
  rw [hI, neg_one_smul, neg_neg]

private theorem w935130 {τ₀ τ : w300491 g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm)
    (hu : IsUnit (τ - w199037 τ₀).det) :
    (I / 2) • ((τ - w199037 τ₀)⁻¹ - ((τ - w199037 τ₀)⁻¹)ᴴ) -
        ((τ - w199037 τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - w199037 τ₀)⁻¹ =
      ((τ - w199037 τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - w199037 τ₀)⁻¹ := by
  have w769121 : (τ - w199037 τ₀) * (τ - w199037 τ₀)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hzu : ((τ - w199037 τ₀)⁻¹)ᴴ * (τ - w199037 τ₀)ᴴ = 1 := by
    rw [← conjTranspose_mul, w769121, conjTranspose_one]
  have hsum : ((τ - w199037 τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - w199037 τ₀)⁻¹ +
      ((τ - w199037 τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - w199037 τ₀)⁻¹ =
      (I / 2) • ((τ - w199037 τ₀)⁻¹ - ((τ - w199037 τ₀)⁻¹)ᴴ) := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, w759753 h₀ hτ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, hzu, Matrix.one_mul, Matrix.mul_assoc, w769121, Matrix.mul_one]
  rw [← hsum]
  abel

private theorem w826649 {τ : w300491 g} (hτ : τ ∈ w499241 g) : ((τ.map im).map ofReal).PosDef :=
  w989264.mpr hτ.2

private theorem w070120 {τ₀ τ : w300491 g} (h₀ : τ₀ ∈ w499241 g) (hτ : τ ∈ w499241 g) :
    IsUnit (τ - w199037 τ₀).det := by
  rw [← isUnit_iff_isUnit_det]
  refine w914191 ((w826649 hτ).add (w826649 h₀)) fun v w573381 => ?_
  rw [w759753 h₀.1 hτ.1, smul_mulVec, sub_mulVec, w573381, sub_zero, dotProduct_smul,
    w250750, w573381, star_zero, zero_dotProduct, smul_zero]

private theorem w007944 {τ₀ s : w300491 g} (h₀ : τ₀ ∈ w499241 g) (hs : s ∈ w739387 τ₀) :
    IsUnit ((τ₀ - w199037 τ₀)⁻¹ + s).det := by
  rw [← isUnit_iff_isUnit_det]
  have hP := hs.2
  rw [w867623 h₀] at hP
  refine w914191 hP fun v w573381 => ?_
  rw [sub_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w573381,
    mulVec_zero, mulVec_zero, dotProduct_sub, dotProduct_smul, dotProduct_sub,
    w250750, w573381]
  simp

private theorem w767754 {τ₀ τ : w300491 g} (h₀ : τ₀ ∈ w499241 g) (hτ : τ ∈ w499241 g) :
    co τ₀ τ ∈ w739387 τ₀ ∧ w840275 τ₀ (co τ₀ τ) = τ := by
  have hu := w070120 h₀ hτ
  have hsymm : (co τ₀ τ).IsSymm :=
    (hτ.1.sub (w509734 h₀.1)).inv.sub (h₀.1.sub (w509734 h₀.1)).inv
  have hz : (τ₀ - w199037 τ₀)⁻¹ + co τ₀ τ = (τ - w199037 τ₀)⁻¹ := by
    simp [co]
  refine ⟨⟨hsymm, ?_⟩, ?_⟩
  · rw [w867623 h₀, hz, w935130 h₀.1 hτ.1 hu]
    have hzu : IsUnit (τ - w199037 τ₀)⁻¹ :=
      isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu)
    exact (IsUnit.posDef_star_left_conjugate_iff hzu).mpr (w826649 hτ)
  · rw [w840275, hz, nonsing_inv_nonsing_inv _ hu]
    abel

private theorem w405297 {τ₀ s : w300491 g} (h₀ : τ₀ ∈ w499241 g) (hs : s ∈ w739387 τ₀) :
    w840275 τ₀ s ∈ w499241 g ∧ co τ₀ (w840275 τ₀ s) = s := by
  have hz := w007944 h₀ hs
  have hsub : w840275 τ₀ s - w199037 τ₀ = ((τ₀ - w199037 τ₀)⁻¹ + s)⁻¹ := by
    rw [w840275]
    abel
  have w826981 : ((τ₀ - w199037 τ₀)⁻¹ + s).IsSymm := (h₀.1.sub (w509734 h₀.1)).inv.add hs.1
  have w138074 : (w840275 τ₀ s).IsSymm := (w509734 h₀.1).add w826981.inv
  have hu : IsUnit (w840275 τ₀ s - w199037 τ₀).det := by
    rw [hsub]
    exact isUnit_nonsing_inv_det _ hz
  have key := w935130 h₀.1 w138074 hu
  rw [hsub, nonsing_inv_nonsing_inv _ hz] at key
  have hM := hs.2
  rw [w867623 h₀, key] at hM
  refine ⟨⟨w138074, w989264.mp
    ((IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).mpr hz)).mp hM)⟩, ?_⟩
  rw [co, hsub, nonsing_inv_nonsing_inv _ hz]
  abel

private theorem w096520 {τ₀ : w300491 g} (h₀ : τ₀ ∈ w499241 g) : Convex ℝ (w739387 τ₀) := by
  rw [convex_iff_forall_pos]
  intro s hs t ht a b ha hb hab
  refine ⟨(hs.1.smul a).add (ht.1.smul b), ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have w759487 : (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
        (a • s + (1 - a) • t)ᴴ * (τ₀.map im).map ofReal * (a • s + (1 - a) • t) =
      (a : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s) +
        ((1 - a : ℝ) : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - tᴴ * (τ₀.map im).map ofReal * t) +
        ((a * (1 - a) : ℝ) : ℂ) • ((s - t)ᴴ * (τ₀.map im).map ofReal * (s - t)) := by
    rw [← Complex.coe_smul a s, ← Complex.coe_smul (1 - a) t]
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, star_def, conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul]
    push_cast
    match_scalars <;> ring
  rw [w759487]
  have hY : ((τ₀.map im).map ofReal).PosSemidef := (w826649 h₀).posSemidef
  refine ((hs.2.smul (a := (a : ℂ)) ?_).add (ht.2.smul (a := ((1 - a : ℝ) : ℂ)) ?_)).add_posSemidef
    ((hY.conjTranspose_mul_mul_same (s - t)).smul (a := ((a * (1 - a) : ℝ) : ℂ)) ?_)
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast (mul_pos ha hb).le

private theorem w154573 {τ₀ : w300491 g} (h₀ : τ₀ ∈ w499241 g) :
    ∃ O, IsOpen O ∧ w739387 τ₀ = O ∩ {s | s.IsSymm} := by
  have w760975 : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    w021576 (w158618 h₀.1).inv
  refine ⟨{s | ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
      sᴴ * (τ₀.map im).map ofReal * s).PosDef}, w014102 ?_ fun s => ?_, ?_⟩
  · exact continuous_const.sub
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_mul s (w826649 h₀).isHermitian)
    rw [IsHermitian, conjTranspose_smul, w760975]
    norm_num
  · ext s
    simp only [w739387, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_comm

private theorem w250414 {τ₀ : w300491 g} (h₀ : τ₀ ∈ w499241 g) :
    ContinuousOn (co τ₀) (w499241 g) := by
  intro τ hτ
  have w557112 := w070120 h₀ hτ
  have hinv : ContinuousAt Inv.inv (τ - w199037 τ₀) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ w557112.ne_zero
  have hsub : ContinuousAt (fun x : w300491 g => x - w199037 τ₀) τ :=
    (continuous_id.sub continuous_const).continuousAt
  exact ((ContinuousAt.comp (f := fun x : w300491 g => x - w199037 τ₀) hinv hsub).sub
    continuousAt_const).continuousWithinAt

private theorem w234107 {τ₀ : w300491 g} (h₀ : τ₀ ∈ w499241 g) :
    ContinuousOn (w840275 τ₀) (w739387 τ₀) := by
  intro s hs
  have w557112 := w007944 h₀ hs
  have hinv : ContinuousAt Inv.inv ((τ₀ - w199037 τ₀)⁻¹ + s) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ w557112.ne_zero
  have w081924 : ContinuousAt (fun x : w300491 g => (τ₀ - w199037 τ₀)⁻¹ + x) s :=
    (continuous_const.add continuous_id).continuousAt
  exact (continuousAt_const.add
    (ContinuousAt.comp (f := fun x : w300491 g => (τ₀ - w199037 τ₀)⁻¹ + x) hinv w081924)).continuousWithinAt

theorem w083142 : w939296 := by
  intro g τ₀ h₀
  exact ⟨fun τ hτ => w767754 h₀ hτ,
    fun s hs => ⟨(w405297 h₀ hs).1, (w405297 h₀ hs).2,
      (isUnit_iff_ne_zero.mp (w007944 h₀ hs))⟩,
    sub_self _, w096520 h₀, w154573 h₀, w250414 h₀, w234107 h₀⟩

end w810138

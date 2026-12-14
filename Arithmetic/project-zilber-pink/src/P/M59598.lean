import P.M18732
import P.M07346
import P.M53340

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {t : v460876 g ℝ} {τ τ' : w300491 g}

def w915899 (ε : ℝ) (t : v460876 g ℝ) : Prop := 0 < ε ∧ (-(J (Fin g) ℝ * t) - ε • 1).PosSemidef
def w527443 (t : v460876 g ℝ) (τ : w300491 g) : Prop := τ ∈ w499241 g ∧ w040329 τ * t = t * w040329 τ

theorem w504903 {A B : v460876 g ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (Y : v460876 g ℝ) :
    0 ≤ (Yᵀ * A * Y * B).trace ∧ (A.PosDef → (Yᵀ * A * Y * B).trace = 0 → Y = 0) := by
  obtain ⟨R, rfl⟩ := w107632.v263823 B hB
  rw [show (Yᵀ * A * Y * (Rᵀ * R)).trace = ((Y * Rᵀ)ᵀ * A * (Y * Rᵀ)).trace by
    rw [← mul_assoc, trace_mul_comm, transpose_mul, transpose_transpose]; simp only [mul_assoc]]
  exact ⟨(hA.conjTranspose_mul_mul_same (Y * Rᵀ)).trace_nonneg, fun h e => hB.isUnit.mul_right_cancel (by
    rw [← mul_assoc, w587743 h e, zero_mul, zero_mul])⟩

theorem v388146 (A : v460876 g ℝ) (ε : ℝ) : (J (Fin g) ℝ)ᴴ * (-(J (Fin g) ℝ * A) - ε • 1) * J (Fin g) ℝ = -(A * J (Fin g) ℝ) - ε • 1 := by
  rw [conjTranspose_eq_transpose_of_trivial, J_transpose]
  simp [mul_sub, add_mul, ← mul_assoc, J_squared, sub_eq_add_neg, mul_add]

theorem w798525 {A : v460876 g ℝ} (h : (-(J (Fin g) ℝ * A)).PosDef) : (-(A * J (Fin g) ℝ)).PosDef := by
  have := v388146 A 0
  simp only [zero_smul, sub_zero] at this
  exact this ▸ h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)))

theorem w915899.v585129 {ε : ℝ} (h : w915899 ε t) : (-(J (Fin g) ℝ * t)).PosDef := by
  simpa using PosDef.posSemidef_add h.2 (PosDef.one.smul h.1)

theorem w915899.v657442 {ε : ℝ} (h : w915899 ε t) : w238469 t := by
  have := h.v585129.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg] at this
  rw [w238469, this, neg_add_cancel]

theorem v202846 {A : v460876 g ℝ} (hs : Aᵀ = A) {a ε : ℝ} (h : ∀ i j, |A i j| ≤ a) (hε : Fintype.card (w613553 g) * a ≤ ε) :
    (A + ε • 1).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by simp [IsHermitian, hs], fun x => ?_⟩
  have h1 : ∑ i, ∑ j, -(a / 2 * (x i * x i) + a / 2 * (x j * x j)) ≤ x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (mul_self_nonneg (x i + x j)),
      mul_nonneg (sub_nonneg.2 this.2) (mul_self_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have h2 : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [show x ⬝ᵥ x = ∑ i, x i * x i from rfl]
  linarith [mul_le_mul_of_nonneg_right hε h2]

theorem w449225 {A : v460876 g ℝ} {a : ℝ} (h : ∀ i j, |A i j| ≤ a) (i j) : |(J (Fin g) ℝ * A) i j| ≤ a ∧ |(A * J (Fin g) ℝ) i j| ≤ a := by
  constructor
  · rcases i with i | i <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _
  · rcases j with j | j <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _

theorem w915899.add {ε δ a : ℝ} (h : w915899 (ε + δ) t) (h0 : 0 < ε) {u : v460876 g ℝ} (hu : w238469 u) (ha : ∀ i j, |u i j| ≤ a)
    (hδ : Fintype.card (w613553 g) * a ≤ δ) : w915899 ε (t + u) := by
  refine ⟨h0, ?_⟩
  convert h.2.add (v202846 (A := -(J (Fin g) ℝ * u)) (by
    rw [transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg, eq_neg_of_add_eq_zero_left hu])
    (fun i j => (abs_neg _).trans_le (w449225 ha i j).1) hδ) using 1
  rw [mul_add]
  module

theorem w915899.conv {ε δ a b : ℝ} {u : v460876 g ℝ} (h : w915899 ε t) (h' : w915899 δ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < a + b) :
    w915899 (a * ε + b * δ) (a • t + b • u) := by
  refine ⟨by nlinarith [h.1, h'.1, mul_nonneg ha h.1.le, mul_nonneg hb h'.1.le, mul_pos e (mul_pos h.1 h'.1),
    mul_nonneg ha (mul_self_nonneg ε), mul_nonneg hb (mul_self_nonneg δ)], ?_⟩
  convert (h.2.smul ha).add (h'.2.smul hb) using 1
  rw [mul_add, mul_smul_comm, mul_smul_comm]
  module

theorem w665366 {α : Type} [TopologicalSpace α] {a b : α → Matrix (Fin g) (Fin g) ℝ} (ha : Continuous a)
    (hb : Continuous b) {x : α} (u : IsUnit (b x).det) :
    ContinuousAt (fun x => (a x * (b x)⁻¹).map ofReal + I • (b x)⁻¹.map ofReal) x := by
  have c1 : ContinuousAt (fun x => (b x)⁻¹) x :=
    (continuousAt_matrix_inv (b x) (NormedRing.inverse_continuousAt u.unit)).comp hb.continuousAt
  have c2 : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map ofReal := continuous_id.matrix_map continuous_ofReal
  exact (c2.continuousAt.comp (ha.continuousAt.mul c1)).add ((c2.continuousAt.comp c1).const_smul I)

variable (h1 : v804937)
include h1

theorem w509256 (h : τ ∈ w499241 g) {a c : ℝ} (ha : ∀ i j, |w040329 τ i j| ≤ a) (c0 : 0 < c)
    (hc : Fintype.card (w613553 g) * a ≤ c) : w915899 c⁻¹ (w040329 τ) := by
  obtain ⟨w630743, -, w030712, -⟩ := (h1 g).1 τ h
  have p := w798525 w030712
  have s : (w040329 τ * J (Fin g) ℝ)ᵀ = w040329 τ * J (Fin g) ℝ := neg_injective p.1.eq
  have e : w814766 τ * (w040329 τ * J (Fin g) ℝ) = -1 := by
    rw [w814766]; linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ - J (Fin g) ℝ * w630743 * J (Fin g) ℝ
  have e' : w040329 τ * J (Fin g) ℝ * w814766 τ = -1 := by rw [mul_assoc, w604729, w630743]
  refine ⟨inv_pos.2 c0, ?_⟩
  convert ((p.posSemidef.conjTranspose_mul_mul_same (w814766 τ - c⁻¹ • 1)).add
    ((v202846 s (fun i j => (w449225 ha i j).2) hc).smul (mul_self_nonneg c⁻¹))) using 1
  rw [conjTranspose_sub, w030712.1.eq, conjTranspose_smul, conjTranspose_one, star_trivial, ← w814766]
  simp only [sub_mul, mul_sub, mul_neg, neg_mul, e, e', smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul, inv_mul_cancel_right₀ c0.ne']
  module

theorem w799224 {ε : ℝ} (h : w915899 ε t) (f : w527443 t τ) {A : v460876 g ℝ} (hA : A * t = t * A) : w040329 τ * A = A * w040329 τ := by
  obtain ⟨w630743, -, w030712, -⟩ := (h1 g).1 τ f.1
  have a := w504903 h.v585129.posSemidef (w798525 w030712) (w040329 τ * A - A * w040329 τ)
  have b := w504903 w030712.posSemidef (w798525 h.v585129) (w040329 τ * A - A * w040329 τ)
  refine sub_eq_zero.1 (a.2 h.v585129 (le_antisymm (le_of_le_of_eq (le_add_of_nonneg_right b.1) ?_) a.1))
  rw [← trace_add, w814766, ← trace_zero (w613553 g) ℝ]
  generalize (w040329 τ * A - A * w040329 τ)ᵀ = Z
  congr 1
  linear_combination (norm := noncomm_ring) Z * J (Fin g) ℝ * (w630743 * A * t - t * A * w630743 - hA - f.2 * A * w040329 τ -
    w040329 τ * hA * w040329 τ - w040329 τ * A * f.2) * J (Fin g) ℝ

theorem w324158 (h : τ ∈ w499241 g) (h' : τ' ∈ w499241 g) (k : w040329 τ * w040329 τ' = w040329 τ' * w040329 τ) : τ' = τ := by
  obtain ⟨w630743, -, w367541, -⟩ := (h1 g).1 τ h
  obtain ⟨w030712, -, w437510, -⟩ := (h1 g).1 τ' h'
  refine (h1 g).2.1 h' h ((w367541.add w437510).isUnit.mul_left_cancel ?_)
  rw [w814766, w814766]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (w630743 - w030712 - k)

theorem w345936 (ht : w238469 t) (f : w527443 t τ) : 2 * |(w040329 τ * t).trace| ≤ Fintype.card (w613553 g) - (t * t).trace := by
  obtain ⟨w630743, w367541, w030712, -⟩ := (h1 g).1 τ f.1
  have k : ∀ u : v460876 g ℝ, w238469 u → w040329 τ * u = u * w040329 τ → 2 * (w040329 τ * u).trace ≤ Fintype.card (w613553 g) - (u * u).trace :=
    fun u (hu : _ = _) e => by
      have := (w504903 w030712.posSemidef (w798525 w030712) (w040329 τ + u)).1
      rw [w238469] at w367541
      rw [show (w040329 τ + u)ᵀ * w814766 τ * (w040329 τ + u) * -(w040329 τ * J (Fin g) ℝ) = J (Fin g) ℝ * (w040329 τ * u + w040329 τ * u - 1 + u * u) * J (Fin g) ℝ by
        rw [w814766, transpose_add]
        linear_combination (norm := noncomm_ring) (w367541 + hu) * w040329 τ * (w040329 τ + u) * w040329 τ * J (Fin g) ℝ +
          J (Fin g) ℝ * (w630743 - e - (w040329 τ + u) * (w630743 * w040329 τ + e * w040329 τ + u * w630743)) * J (Fin g) ℝ,
        trace_mul_comm, ← mul_assoc, J_squared] at this
      simp only [neg_mul, one_mul, trace_neg, trace_add, trace_sub, trace_one] at this
      linarith
  have a := k t ht f.2
  have b := k (-t) (by rw [w238469, transpose_neg, neg_mul, mul_neg, ← neg_add, show _ = _ from ht, neg_zero]) (by simp [f.2])
  simp only [mul_neg, neg_mul, neg_neg, trace_neg] at b
  cases abs_cases (w040329 τ * t).trace <;> linarith

theorem w915899.v159054 {ε : ℝ} (h : w915899 ε t) (f : τ ∈ w499241 g) : ε * (w814766 τ).trace ≤ (-(t * w040329 τ)).trace := by
  have := (w504903 (v388146 t ε ▸ h.2.conjTranspose_mul_mul_same _) ((h1 g).1 τ f).2.2.1 1).1
  rwa [transpose_one, one_mul, mul_one, sub_mul, neg_mul, mul_assoc, w604729, smul_mul_assoc, one_mul, trace_sub,
    trace_smul, sub_nonneg] at this

theorem w915899.w236842 {ε : ℝ} (h : w915899 ε t) (f : w527443 t τ) :
    2 * (ε * (w814766 τ).trace) ≤ Fintype.card (w613553 g) - (t * t).trace := by
  have := h.v159054 h1 f.1
  rw [← f.2, trace_neg] at this
  linarith [w345936 h1 h.v657442 f, neg_abs_le (w040329 τ * t).trace]

theorem w115587 (b : ℝ) : IsCompact {τ ∈ w499241 g | (w814766 τ).trace ≤ b} := by
  let K : Set (v460876 g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧ J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ Q.trace ≤ b}
  have hK : IsCompact K := (isCompact_Icc (a := -b) (b := b)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and (isClosed_le (by fun_prop) continuous_const)))
    fun Q hQ i j => abs_le.1 ((w701199 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2)
  have k : ∀ Q ∈ K, ∃ τ ∈ w499241 g, w814766 τ = Q := fun Q hQ =>
    (v403300 (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1).imp fun τ h =>
      ⟨h.1, by simp [w814766, h.2, ← mul_assoc, J_squared]⟩
  let y : v460876 g ℝ → Matrix (Fin g) (Fin g) ℝ := fun Q => (J (Fin g) ℝ * Q).toBlocks₂₁⁻¹
  let φ : v460876 g ℝ × Matrix (Fin g) (Fin g) ℝ → w300491 g := fun p =>
    ((J (Fin g) ℝ * p.1).toBlocks₁₁ * p.2).map ofReal + I • p.2.map ofReal
  have u : ∀ τ ∈ w499241 g, IsUnit (τ.map im).det := fun τ h => (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have e : ∀ τ ∈ w499241 g, φ (w814766 τ, y (w814766 τ)) = τ := fun τ h => by
    simp only [φ, y, w604729, w040329, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ (u τ h),
      nonsing_inv_mul_cancel_right _ _ (u τ h)]
    ext i j
    simp [mul_comm I]
  have c : ∀ a b : Fin g → w613553 g, Continuous fun Q : v460876 g ℝ => (J (Fin g) ℝ * Q).submatrix a b := fun a b => by fun_prop
  convert hK.image_of_continuousOn (f := fun Q => φ (Q, y Q)) fun Q hQ => ContinuousAt.continuousWithinAt ?_
  · ext τ
    refine ⟨fun h => ⟨_, ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ h.1).2.2.1.posSemidef,
      by rw [w604729, ((h1 g).1 τ h.1).1], h.2⟩, e τ h.1⟩, ?_⟩
    rintro ⟨Q, hQ, rfl⟩
    obtain ⟨τ, h, rfl⟩ := k Q hQ
    simp only [e τ h]
    exact ⟨h, hQ.2.2⟩
  · obtain ⟨τ, h, rfl⟩ := k Q hQ
    have c1 : Continuous fun Q : v460876 g ℝ => (J (Fin g) ℝ * Q).toBlocks₁₁ := c .inl .inl
    have c2 : Continuous fun Q : v460876 g ℝ => (J (Fin g) ℝ * Q).toBlocks₂₁ := c .inr .inl
    refine w665366 c1 c2 ?_
    rw [w604729, w040329, toBlocks_fromBlocks₂₁]
    exact isUnit_nonsing_inv_det _ (u τ h)

theorem w539043 (h : τ ∈ w499241 g) : w527443 t τ ↔ w805591 τ * t.map ofReal * w073643 τ = 0 := by
  obtain ⟨-, w367541, -, -, w908106⟩ := (h1 g).1 τ h
  have a : (w040329 τ).map ofReal * w073643 τ = I • w073643 τ := (w908106 _).2 rfl
  have mm : ∀ A B : v460876 g ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal := fun A B =>
    Matrix.map_mul (f := ofRealHom)
  refine ⟨fun f => ?_, fun e => ⟨h, ?_⟩⟩
  · have b : w805591 τ = (w073643 τ)ᵀ * (J (Fin g) ℝ).map ofReal := by
      rw [show (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ from Matrix.map_J _ ofRealHom]
      simp [w805591, w073643, J, transpose_fromRows, h.1.eq, fromCols_mul_fromBlocks]
    have c : w805591 τ * (w040329 τ).map ofReal = -I • w805591 τ := by
      rw [b, Matrix.mul_assoc, ← mm, eq_neg_of_add_eq_zero_right w367541, Matrix.map_neg _ ofReal_neg, mm, Matrix.mul_neg,
        ← Matrix.mul_assoc, transpose_map, ← transpose_mul, a, transpose_smul, Matrix.smul_mul, neg_smul]
    have := congrArg (fun A : v460876 g ℝ => w805591 τ * A.map ofReal * w073643 τ) f.2
    simp only [mm, ← Matrix.mul_assoc, c] at this
    rw [Matrix.mul_assoc _ ((w040329 τ).map ofReal), a, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, neg_smul,
      neg_eq_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
    exact this.resolve_left (by simp)
  · rw [Matrix.mul_assoc, ← fromRows_toRows (_ * w073643 τ), w805591, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at e
    have b : t.map ofReal * w073643 τ = w073643 τ * (t.map ofReal * w073643 τ).toRows₂ := by
      nth_rw 2 [w073643]
      rw [fromRows_mul, ← e, Matrix.one_mul, fromRows_toRows]
    refine sub_eq_zero.1 (add_eq_left.1 ((w908106 _).1 (show _ * w073643 τ = I • w073643 τ from ?_)))
    rw [Matrix.map_add _ ofReal_add, Matrix.map_sub _ ofReal_sub, mm, mm, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, a, Matrix.mul_smul, b, ← Matrix.mul_assoc, a, Matrix.smul_mul, sub_self,
      add_zero]

theorem w371517 (w911673 : w939296) (h7 : w438664) (w376869 : w080348) {𝔫 : Lie g} {τ : w300491 g} (h : w496948 𝔫 τ)
    (hm : ∀ τ' ∈ v460018 𝔫 τ, (-(t * w040329 τ)).trace ≤ (-(t * w040329 τ')).trace) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔫)
    (ha : w040329 τ * Y + Y * w040329 τ = 0) : 0 ≤ (t * (w040329 τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, w560602⟩ := w911673 g τ h.1
  obtain ⟨-, w747348, w583709, w462446⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := w747348 Y ha (w778110 h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ w739387 τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp w560602 fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have w915672 := ge_of_tendsto (((by fun_prop : Continuous fun A : v460876 g ℝ =>
    (t * (w040329 τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr w575353
    have d1 := hm _ ((w376869 g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((w462446 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (w583709 _ hr).1
    rw [show w237774 τ ((r : ℂ) • s) = r • Y by
      rw [← s2, w237774, w237774, w596062, w596062, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [Function.comp_apply] at d1 ⊢
    generalize w040329 (w840275 τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = w040329 τ - r • (w040329 τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) w575353)
  rw [mul_add, trace_add] at w915672
  linarith

theorem w986908 (h5 : w311857) (w911673 : w939296) (h7 : w438664) (w376869 : w080348) (w004267 : w973823) {𝔫 : Lie g} (h : w496948 𝔫 τ) {ε : ℝ}
    (c : w915899 ε t) (ht : t ∈ w398963 𝔫) : ∃ τ₁ ∈ v460018 𝔫 τ, w527443 t τ₁ := by
  have K := w115587 (g := g) h1 ((-(t * w040329 τ)).trace / ε)
  have cc := (h1 g).2.2.1.mono (Set.sep_subset _ fun τ' => (w814766 τ').trace ≤ (-(t * w040329 τ)).trace / ε)
  have hm : ∀ τ' ∈ w499241 g, (-(t * w040329 τ')).trace ≤ (-(t * w040329 τ)).trace → (w814766 τ').trace ≤ _ := fun τ' a b =>
    (le_div_iff₀' c.1).2 ((c.v159054 h1 a).trans b)
  obtain ⟨τ₁, m1, m0⟩ := (K.of_isClosed_subset (cc.preimage_isClosed_of_isClosed K.isClosed
    ((w398963 𝔫).closed_of_finiteDimensional.preimage (continuous_sub_right (w040329 τ)))) Set.inter_subset_left).exists_isMinOn
    ⟨τ, ⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩ (f := fun τ => (-(t * w040329 τ)).trace)
    ((by fun_prop : Continuous fun A : v460876 g ℝ => (-(t * A)).trace).comp_continuousOn (cc.mono Set.inter_subset_left))
  have w066881 : ∀ τ' ∈ v460018 𝔫 τ, (-(t * w040329 τ₁)).trace ≤ (-(t * w040329 τ')).trace := fun τ' h' => (le_total _ _).elim
    (fun a => m0 ⟨⟨h'.1, hm τ' h'.1 a⟩, h'.2⟩) (le_trans (m0 ⟨⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩))
  obtain ⟨n1, e, -⟩ := (w004267 g 𝔫 τ h).2.1 τ₁ ⟨m1.1.1, m1.2⟩
  rw [← e] at w066881
  obtain ⟨w630743, -⟩ := (h1 g).1 τ₁ n1.1
  have w464246 : ∀ B, w040329 τ₁ * (w040329 τ₁ * B - B * w040329 τ₁) + (w040329 τ₁ * B - B * w040329 τ₁) * w040329 τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) w630743 * B - B * w630743
  have w475049 : ∀ Y ∈ w398963 𝔫, w040329 τ₁ * Y + Y * w040329 τ₁ = 0 → (t * Y).trace = 0 := fun Y hY ha => by
    have e : w040329 τ₁ * (w040329 τ₁ * Y - Y * w040329 τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) w630743 * (Y + Y) - w040329 τ₁ * ha
    have c1 := w371517 h1 w911673 h7 w376869 n1 w066881 (w365572 n1 hY) (w464246 Y)
    have c2 := w371517 h1 w911673 h7 w376869 n1 w066881 (neg_mem (w365572 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, w464246, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith

  exact ⟨τ₁, ⟨m1.1.1, m1.2⟩, n1.1, (sub_eq_zero.1 ((h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (w365572 n1 ht))
    fun Z w512847 => by rw [w395971, w475049 _ (w365572 n1 w512847) (w464246 Z)])).symm⟩

end w810138.w645496.T

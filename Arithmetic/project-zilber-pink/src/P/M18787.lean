import P.M96930
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G

def w959335 (T : w300491 (g + r)) : w228282.w772616 g r ℂ := fromRows (w476996 T) 0
def w459039 (P : Fin r → Fin r → v460876 g ℂ) (b : w228282.w772616 g r ℂ) (T : w300491 (g + r)) : Matrix (Fin g) (Fin r) ℂ :=
  w805591 (v918804 T) * (w959335 T - b - v644959 P (w959335 T - b))
def w367924 (P : Fin r → Fin r → v460876 g ℂ) (b : w228282.w772616 g r ℂ) (c : w599178 r ℂ) (T : w300491 (g + r)) : w599178 r ℂ :=
  T.submatrix (Fin.natAdd g) (Fin.natAdd g) - c + (2 : ℂ)⁻¹ • w601501 (w959335 T - b) (v644959 P (w959335 T - b) + b)

theorem w111125 (τ : w300491 g) (v : w228282.w772616 g r ℝ) (s : w300491 r) : w476996 (v749107 τ v s) = w805591 τ * v708981 v := by
  ext i j
  simp [w476996, v749107]
theorem w134996 (v : w228282.w772616 g r ℝ) : v708981 v = fromRows (v708981 v.toRows₁) (v708981 v.toRows₂) := by ext (i | i) j <;> rfl
theorem w219570 {τ : w300491 g} (h : τ.IsSymm) : w805591 τ = (w073643 τ)ᵀ * J (Fin g) ℂ := by
  rw [w073643, transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, h.eq, w805591]
  simp
theorem w052129 (l1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) {x : v460876 g ℝ} (hx : w040329 τ * x = x * w040329 τ) :
    w805591 τ * v708981 x * w073643 τ = 0 := by
  obtain ⟨-, h2, -, -, h5⟩ := (l1 g).1 τ h
  have e1 : v708981 (w040329 τ) * w073643 τ = I • w073643 τ := (h5 _).2 rfl
  have e2 : (v708981 (w040329 τ))ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * v708981 (w040329 τ)) := by
    have := congrArg v708981 h2
    rw [w413424, w203413, w203413, show v708981 (J (Fin g) ℝ) = J (Fin g) ℂ from w551462 ofRealHom,
      show v708981 (0 : v460876 g ℝ) = 0 by ext; simp [v708981]] at this
    exact eq_neg_of_add_eq_zero_left this
  have w694113 : w805591 τ * v708981 (w040329 τ) = -(I • w805591 τ) := by
    rw [w219570 h.1, ← Matrix.smul_mul, ← transpose_smul, ← e1, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, e2,
      Matrix.mul_neg, neg_neg]
  have w033666 := congrArg (fun y => w805591 τ * v708981 y * w073643 τ) hx
  simp only [w203413] at w033666
  rw [← Matrix.mul_assoc, w694113, ← Matrix.mul_assoc, Matrix.mul_assoc _ (v708981 (w040329 τ)), e1, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, neg_eq_iff_add_eq_zero, ← add_smul] at w033666
  exact (smul_eq_zero.1 w033666).resolve_left (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem w281695 (l1 : v804937) (w894543 : w907858) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (P : Fin r → Fin r → v460876 g ℚ)
    (hP : ∀ j k, w040329 (v918804 T) * w343542 (P j k) = w343542 (P j k) * w040329 (v918804 T)) (b : w228282.w772616 g r ℂ) (c : w599178 r ℂ) :
    w459039 (fun j k => v083616 (P j k)) b T = w805591 (v918804 T) * (v708981 (w340883 T) - b - w730604 (fun j k => v083616 (P j k)) (v708981 (w340883 T) - b)) ∧
    (w730604 (fun j k => v083616 (P j k)) (v708981 (w340883 T) - b) = v708981 (w340883 T) - b → ∃ f, w367924 (fun j k => v083616 (P j k)) b c T =
      w833695 T - (c + (2 : ℂ)⁻¹ • w176804 ℂ b (v708981 (w340883 T))) -
        (2 : ℂ)⁻¹ • w176804 ℂ (v708981 (w340883 T) - b) (w730604 (fun j k => v083616 (P j k)) f)) := by
  have hτ : v918804 T ∈ w499241 g := hT.2
  have hz : w476996 T = w805591 (v918804 T) * v708981 (w340883 T) := by
    conv_lhs => rw [← ((w894543 g r).1 T hT).1]
    exact w111125 _ _ _
  have h1 : w959335 T = v708981 (w340883 T) - w073643 (v918804 T) * v708981 (w340883 T).toRows₂ := by
    rw [w959335, hz, w805591, w073643, fromRows_mul]
    conv_lhs => rw [w134996, fromCols_mul_fromRows]
    ext (i | i) j
    · simp only [fromRows_apply_inl, Matrix.one_mul, Matrix.neg_mul, Matrix.sub_apply, ← sub_eq_add_neg]; rfl
    · simp only [fromRows_apply_inr, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply]; exact (sub_self _).symm
  have h2 : w805591 (v918804 T) * (w073643 (v918804 T) * v708981 (w340883 T).toRows₂) = 0 := by
    rw [← Matrix.mul_assoc, w805591, w073643, fromCols_mul_fromRows]
    simp
  have h3 : w805591 (v918804 T) * w730604 (fun j k => v083616 (P j k)) (w073643 (v918804 T) * v708981 (w340883 T).toRows₂) = 0 := by
    change w805591 (v918804 T) * v644959 _ _ = 0
    simp only [v644959, Matrix.mul_sum, ← Matrix.mul_assoc, ← w307899, w052129 l1 hτ (hP _ _), Matrix.zero_mul,
      Finset.sum_const_zero]
  have h4 : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = w833695 T - (2 : ℂ)⁻¹ • w176804 ℂ (w959335 T) (v708981 (w340883 T)) := by
    rw [← w968964, w601501, w959335, w134996, w508276, w508276, w833695]
    simp
  have h5 : w176804 ℂ (w073643 (v918804 T) * v708981 (w340883 T).toRows₂)
      (w730604 (fun j k => v083616 (P j k)) (w073643 (v918804 T) * v708981 (w340883 T).toRows₂)) = 0 :=
    w580215 (by rw [transpose_mul, Matrix.mul_assoc _ (w073643 _)ᵀ, ← w219570 hτ.1, Matrix.mul_assoc, h3, Matrix.mul_zero])
  have w911673 : w959335 T - b = v708981 (w340883 T) - b - w073643 (v918804 T) * v708981 (w340883 T).toRows₂ := by rw [h1]; abel
  refine ⟨?_, fun h => ⟨w073643 (v918804 T) * v708981 (w340883 T).toRows₂, ?_⟩⟩
  · change w805591 _ * (_ - w730604 _ _) = _
    rw [w911673, map_sub _ (v708981 (w340883 T) - b)]
    simp only [Matrix.mul_sub, h2, h3, sub_zero]
  · change _ - c + _ • w176804 ℂ _ (w730604 _ _ + b) = _
    rw [h4, w911673, map_sub (w730604 _) (v708981 (w340883 T) - b), h, h1]
    simp only [map_sub, map_add, LinearMap.sub_apply, w419177, h5]
    module

theorem w870509 (w894543 : w907858) {τ : w300491 g} (h : τ ∈ w499241 g) (x : w228282.w772616 g r ℝ) {X η : ℝ} (hX : 2 ≤ X) (hg : (g : ℝ) ≤ X)
    (hη : 0 ≤ η) (hc : w488775 X (w040329 τ)) (hz : w488775 η (w805591 τ * v708981 x)) : w488775 (X ^ 3 * η) (v708981 x) := by
  obtain ⟨-, h1, h2, -⟩ := (w894543 g r).2.1 τ h x 0 isSymm_zero
  rw [w340883, h1, w111125, ← Matrix.mul_assoc] at h2
  have a1 : w488775 η ((w805591 τ * v708981 x).map re) := fun i j => (abs_re_le_norm _).trans (hz i j)
  have a2 : w488775 η ((w805591 τ * v708981 x).map im) := fun i j => (abs_im_le_norm _).trans (hz i j)
  have a3 : Fintype.card (Fin g) * (X * η) ≤ X * (X * η) :=
    mul_le_mul_of_nonneg_right (by simpa using hg) (by positivity)
  have w560602 : η + X * (X * η) ≤ X ^ 3 * η := by
    have : 1 + X * X ≤ X ^ 3 := by nlinarith
    nlinarith
  refine w914652.2 ?_
  rw [← h2]
  rintro (i | i) j
  · exact (w083196 a1 (w267958 (x := τ.map re * (τ.map im)⁻¹) (fun a b => hc (.inl a) (.inl b)) a2) i j).trans
      (by linarith)
  · exact (w418729 (w267958 (x := (τ.map im)⁻¹) (fun a b => hc (.inr a) (.inl b)) a2) i j).trans (by linarith)

theorem w149451 {X : ℝ} (hX : 2 ≤ X) (hg : (Fintype.card (w613553 g) : ℝ) ≤ X) (hr : (Fintype.card (Fin r) : ℝ) ≤ X)
    {P : Fin r → Fin r → v460876 g ℂ} {b : w228282.w772616 g r ℂ} {c : w599178 r ℂ} {T : w300491 (g + r)} (hP : ∀ j k, w488775 (X ^ 1) (P j k))
    (hb : w488775 (X ^ 1) b) (hc : w488775 (X ^ 1) c) (hT : w488775 (X ^ 1) T) : w488775 (X ^ 10) (w459039 P b T) ∧ w488775 (X ^ 14) (w367924 P b c T) := by
  have h0 : (1 : ℝ) ≤ X ^ 1 := by linarith [pow_one X]
  have hz : w488775 (X ^ 1) (w959335 T) := by
    rintro (i | i) j
    · exact hT _ _
    · exact norm_zero.le.trans (by linarith)
  have hy : w488775 (X ^ 2) (w959335 T - b) := w006661 (w083196 hz hb) (w824374 hX 1)
  have hs : ∀ j k : Fin r, w488775 (X ^ 0) (single k j (1 : ℂ)) := fun j k a b => by
    simp only [single, Matrix.of_apply]
    split_ifs <;> simp
  have ha : w488775 (X ^ 7) (v644959 P (w959335 T - b)) :=
    w499122 hX hr fun j => w499122 hX hr fun k => w068051 hX hr (w068051 hX hg (hP j k) hy) (hs j k)
  have ho : w488775 (X ^ 1) (w805591 (v918804 T)) := by
    rintro i (j | j)
    · exact (w136660 i j).trans h0
    · exact (norm_neg _).le.trans (hT _ _)
  have w513829 : w488775 (X ^ 0) (J (Fin g) ℂ) := by
    rw [pow_zero]
    rintro (i | i) (j | j)
    · exact norm_zero.le.trans zero_le_one
    · exact w418729 w136660 i j
    · exact w136660 i j
    · exact norm_zero.le.trans zero_le_one
  have hq : w488775 (X ^ 8) (v644959 P (w959335 T - b) + b) := w006661 (w129098 ha (w593478 hX hb (by norm_num))) (w824374 hX 7)
  have hk : w488775 (X ^ 13) (w601501 (w959335 T - b) (v644959 P (w959335 T - b) + b)) :=
    w006661 (w083196 (w068051 hX hg (w068051 hX hg (w292773 hq) w513829) hy) (w068051 hX hg (w068051 hX hg (w292773 hy) w513829) hq))
      (w824374 hX 12)
  refine ⟨w068051 hX hg ho (w006661 (w083196 (w593478 hX hy (by norm_num)) ha) (w824374 hX 7)),
    w006661 (w129098 (w593478 hX (w006661 (w083196 (fun i j => hT _ _) hc) (w824374 hX 1)) (by norm_num))
      fun i j => le_trans ?_ (hk i j)) (w824374 hX 13)⟩
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem w478415 (P : Fin r → Fin r → v460876 g ℂ) (b : w228282.w772616 g r ℂ) (c : w599178 r ℂ) : w446238 (w459039 P b) ∧ w446238 (w367924 P b c) := by
  have hz : w446238 (w959335 : w300491 (g + r) → _) := by
    rintro (i | i) j
    · exact fun _ h => h _ _
    · exact fun _ _ => differentiable_const _
  have hy := hz.v121055 (w446238.const b)
  have ha : w446238 fun T : w300491 (g + r) => v644959 P (w959335 T - b) :=
    w446238.v078602 fun j => w446238.v078602 fun k => ((w446238.const (P j k)).mul hy).mul (w446238.const _)
  have ho : w446238 fun T : w300491 (g + r) => w805591 (v918804 T) := by
    rintro i (j | j)
    · exact fun _ _ => differentiable_const _
    · exact fun _ h => (h _ _).neg
  have hq := ha.add (w446238.const b)
  exact ⟨ho.mul (hy.v121055 ha), ((w446238.sub' _ _).v121055 (w446238.const c)).add
    ((((hq.v159054.mul (w446238.const _)).mul hy).v121055 ((hy.v159054.mul (w446238.const _)).mul hq)).smul _)⟩

theorem v620471 (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w399601 : w573018) (w605206 : w537219) : w855555 := by
  intro g r b c 𝔥 B L 𝔮 hc ht hj T hT
  obtain ⟨e0, hs, -⟩ := (w894543 g r).1 T hT
  have hα : v879467 (v453658 1 b c) := (((w066881 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have hs' : (w833695 T - v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (w340883 T))).IsSymm := by
    refine hs.sub (IsSymm.map ((hc.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, w601501, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨a1, a2, a3, w560602, w531508⟩ := (w894543 g r).2.1 (v918804 T) hT.2 (w340883 T - w343542 b) _ hs'
  have e1 := w531508 1 (one_mem _) b c hc
  have t1 : toR (1 : v460876 g ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
  rw [((w079641 g).2.2.1 _).1, t1, Matrix.one_mul, sub_add_cancel, w968964 _ (w340883 T - w343542 b), map_sub, w419177, sub_zero, ← w968964,
    sub_add_cancel, e0] at e1
  have e2 := (((w605206 g r _ a1).2.1 𝔥 B L ht).1)
  rw [a2, a3, w560602] at e2
  rw [← e2]
  have hu : IsUnit (v453658 1 b c).det := SymplecticGroup.symplectic_det hα.1
  constructor
  · intro h
    have hi := (w399601 g r _ hα).1
    have := (((w399601 g r _ hi).2.2.2 𝔮 (mk true 𝔥 B L) fun A => by
      rw [hj, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T hT).2.1 h
    rw [← congrArg (w913766 (v453658 1 b c)⁻¹) e1, ← ((w258653 g r _ a1).2.2.2 _ hα).2.2 _ hi, nonsing_inv_mul _ hu,
      ((w079641 (g + r)).2.2.1 _).1] at this
    exact this
  · intro h
    have := (((w399601 g r _ hα).2.2.2 _ _ hj).2.2 _ a1).2.1 h
    rwa [e1] at this

end w228282.w642562.w641763

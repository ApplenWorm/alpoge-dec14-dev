import P.M00384
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}

theorem w994625 {n : Type} [Fintype n] [DecidableEq n] (w279962 w590009 : Matrix n n ℝ) (h0 : w279962.PosDef) (h1 : w590009.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ y, y ⬝ᵥ w279962 *ᵥ y ≤ κ * (y ⬝ᵥ w590009 *ᵥ y)) (p : n → ℝ) :
    p ⬝ᵥ w590009⁻¹ *ᵥ p ≤ κ * (p ⬝ᵥ w279962⁻¹ *ᵥ p) := by
  have e1 : w590009 *ᵥ (w590009⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h1.det_pos.ne'.isUnit, one_mulVec]
  have e0 : w279962 *ᵥ (w279962⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h0.det_pos.ne'.isUnit, one_mulVec]
  generalize w590009⁻¹ *ᵥ p = y at e1 ⊢
  generalize w279962⁻¹ *ᵥ p = z at e0 ⊢
  have hs : w279962ᵀ = w279962 := by simpa using h0.isHermitian.eq
  have e2 : z ⬝ᵥ w279962 *ᵥ y = p ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]
  have w694113 := h0.posSemidef.dotProduct_mulVec_nonneg (y - κ • z)
  have w033666 := h y
  rw [e1, dotProduct_comm y p] at w033666
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_comm y p, dotProduct_comm z p] at w694113
  have w574061 : κ * (p ⬝ᵥ y) ≤ κ * (κ * (p ⬝ᵥ z)) := by nlinarith
  exact le_of_mul_le_mul_left w574061 hκ

theorem w056436 (τ : w300491 g) (hs : τ.IsSymm) (a b : Fin g → ℝ) : v156560 τ (Sum.elim a b) =
    (a - τ.map re *ᵥ b) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (a - τ.map re *ᵥ b) + b ⬝ᵥ τ.map im *ᵥ b := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hs.eq]
  have e : ∀ z, b ⬝ᵥ τ.map re *ᵥ z = (τ.map re *ᵥ b) ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX]
  unfold v156560 w814766 w040329
  rw [neg_mulVec, ← mulVec_mulVec, Matrix.J, fromBlocks_mulVec, fromBlocks_mulVec, dotProduct_neg,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, neg_mulVec, one_mulVec, add_mulVec, ← mulVec_mulVec,
    zero_add, add_zero, dotProduct_add, dotProduct_neg, e, mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

theorem w570132 (v : w541248 g) : (sym v).IsSymm := by
  ext i j
  simp only [transpose_apply, sym, of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · obtain rfl := le_antisymm h1 h2
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

theorem w758361 (v : w541248 g) (S : w300491 g) (hS : S.IsSymm) : sym (v - w074208 S) = sym v - S := by
  ext i j
  simp only [sym, w074208, of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs
  · rfl
  · rw [hS.apply]

theorem w241468 (w030712 : w468798.w710860) (γ : w467740 g) (v : w541248 g) (w573381 : v ∈ w624951 g) (x : w613553 g → ℝ) :
    v156560 (sym (w177209 γ v)) (w154094 ℝ γ *ᵥ x) = v156560 (sym v) x := by
  have e : w040329 (sym (w177209 γ v)) = w919917 ℝ γ (w040329 (sym v)) := ((w030712 g).2.2 γ).2 v w573381
  have hm : ∀ a b : v460876 g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have e1 : w154094 ℝ γ⁻¹ * w154094 ℝ γ = 1 := by
    unfold w154094
    rw [← hm, ← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (by simp) (by simp)
  have w513829 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  have e2 : (w154094 ℝ γ)ᵀ * J (Fin g) ℝ * w154094 ℝ γ = J (Fin g) ℝ := by
    unfold w154094
    rw [← w513829, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]
  unfold v156560 w814766
  rw [e, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec]
  congr 2
  unfold w919917
  calc _ = -((w154094 ℝ γ)ᵀ * J (Fin g) ℝ * w154094 ℝ γ * w040329 (sym v) * (w154094 ℝ γ⁻¹ * w154094 ℝ γ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by rw [e1, e2, Matrix.mul_one]

theorem w842817 (w350689 : w680026) (a : w901829 g) (ha : a.v014755) (t : ℂ) (ht : t ∈ ball a.c a.R) (p : Fin g → ℝ) :
    v156560 (sym (a.β t)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * v156560 (sym (a.β a.c)) (Sum.elim p 0) ∧
    v156560 (sym (a.β a.c)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * v156560 (sym (a.β t)) (Sum.elim p 0) := by
  obtain ⟨hR, han, hm⟩ := ha
  have hr : 0 < a.R - ‖t - a.c‖ := by simpa [dist_eq_norm] using ht
  have hκ : 0 < (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) := by positivity
  have hP : ∀ u ∈ ball a.c a.R, ((sym (a.β u)).map im).PosDef := fun u hu => (hm hu).2
  have key : ∀ y : Fin g → ℝ,
      y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β t)).map im *ᵥ y) ∧
      y ⬝ᵥ (sym (a.β t)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have w588651 : ∀ u, (∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j).im = y ⬝ᵥ (sym (a.β u)).map im *ᵥ y := by
      intro u
      simp [dotProduct, mulVec]
    have hd : ∀ i j, DifferentiableOn ℂ (fun u => sym (a.β u) i j) (ball a.c a.R) := by
      intro i j
      simp only [sym, of_apply]
      split_ifs
      · exact differentiableOn_pi.1 han.differentiableOn _
      · exact differentiableOn_pi.1 han.differentiableOn _
    have := w350689 (fun u => ∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j) a.c a.R
      (DifferentiableOn.fun_sum fun i _ => (DifferentiableOn.fun_sum fun j _ => (hd i j).mul_const _).const_mul _)
      (fun u hu => by
        change 0 < Complex.im _
        rw [w588651]
        simpa using (hP u hu).dotProduct_mulVec_pos hy) t ht
    simp only [w588651] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr, le_div_iff₀ hr]
    constructor <;> linarith [this.1, this.2]
  simp only [w056436 _ (w570132 _), mulVec_zero, sub_zero, dotProduct_zero, add_zero]
  exact ⟨w994625 _ _ (hP _ (mem_ball_self hR)) (hP _ ht) _ hκ (fun y => (key y).1) p,
    w994625 _ _ (hP _ ht) (hP _ (mem_ball_self hR)) _ hκ (fun y => (key y).2) p⟩

theorem w531354 (p q : Fin g → ℝ) (w190203 : q ≠ 0) : ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧ S *ᵥ q = p := by
  have hn : q ⬝ᵥ q ≠ 0 := fun h => w190203 (dotProduct_self_eq_zero.1 h)
  refine ⟨(q ⬝ᵥ q)⁻¹ • (vecMulVec p q + vecMulVec q p) - ((p ⬝ᵥ q) / (q ⬝ᵥ q) ^ 2) • vecMulVec q q, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · have e : ∀ a b : Fin g → ℝ, vecMulVec a b *ᵥ q = (b ⬝ᵥ q) • a := by
      intro a b
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec, e, e, e]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

theorem w158765 : w316957 := by
  intro _ w367541 w030712 w350689 g a ha t ht x
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  generalize x ∘ Sum.inl = p at hx
  generalize x ∘ Sum.inr = q at hx
  subst hx
  by_cases w190203 : q = 0
  · subst w190203
    exact w842817 w350689 a ha t ht p
  obtain ⟨S, hS, w641307⟩ := w531354 p q w190203
  have hSc : (S.map ofReal).IsSymm := hS.map _
  have w588651 : ∀ τ : w300491 g, (τ - S.map ofReal).map im = τ.map im := fun τ => by ext i j; simp
  have w795422 : ∀ τ : w300491 g, (τ - S.map ofReal).map re = τ.map re - S := fun τ => by ext i j; simp
  have hmem : ∀ v ∈ w624951 g, v - w074208 (S.map ofReal) ∈ w624951 g := fun v w573381 =>
    ⟨w570132 _, by rw [w758361 _ _ hSc, w588651]; exact w573381.2⟩
  let γ : w467740 g := SymplecticGroup.symJ (Fin g) ℤ
  have hγ : w154094 ℝ γ *ᵥ Sum.elim 0 q = Sum.elim (-q) 0 := by
    have w513829 : w154094 ℝ γ = J (Fin g) ℝ := by
      ext (i | i) (j | j) <;> simp [w154094, γ, Matrix.J, Matrix.one_apply]
    rw [w513829, Matrix.J, fromBlocks_mulVec]
    simp [neg_mulVec]
  have w573381 : ∀ v ∈ w624951 g, v156560 (sym v) (Sum.elim p q) = v156560 (sym (w177209 γ (v - w074208 (S.map ofReal)))) (Sum.elim (-q) 0) := by
    intro v w573381
    rw [← hγ, w241468 w030712 γ _ (hmem v w573381), w056436 _ (w570132 _), w056436 _ (w570132 _), w758361 _ _ hSc, w588651, w795422,
      sub_mulVec, w641307, zero_sub, neg_sub]
  have w112801 : w901829.v014755 ⟨a.c, a.R, fun u => w177209 γ (a.β u - w074208 (S.map ofReal))⟩ :=
    ⟨ha.1, ((w030712 g).2.2 γ).1.comp (ha.2.1.sub analyticOnNhd_const) fun u hu => hmem _ (ha.2.2 hu),
      fun u hu => ((w367541 g).2.2.2 γ _ (hmem _ (ha.2.2 hu))).2.1⟩
  have := w842817 w350689 _ w112801 t ht (-q)
  rw [← w573381 _ (ha.2.2 ht), ← w573381 _ (ha.2.2 (mem_ball_self ha.1))] at this
  exact this

end w810138.w527224

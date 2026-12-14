import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w842263 (E : Matrix ι ι ℤ) (h : Eᵀ = -E) : ∃ (G : ℕ) (C : Matrix (Fin G) ι ℤ) (f : Matrix ι (Fin G) ℤ), C * f = 1 ∧
    ∀ x, C *ᵥ x = 0 ↔ ∀ y, C *ᵥ y = 0 → x ⬝ᵥ E *ᵥ y = 0 := by
  have sk : ∀ x y : ι → ℤ, x ⬝ᵥ E *ᵥ y = -(y ⬝ᵥ E *ᵥ x) := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]
  obtain ⟨F, hF, hm⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℤ (ι → ℤ))
    {F | ∀ x ∈ F, ∀ y ∈ F, x ⬝ᵥ E *ᵥ y = 0} ⟨⊥, fun x hx y _ => by simp [(Submodule.mem_bot ℤ).1 hx]⟩
  have pp : ∀ v, (∀ y ∈ F, v ⬝ᵥ E *ᵥ y = 0) → v ∈ F := fun v w573381 => by
    by_contra hn
    refine hm (F ⊔ Submodule.span ℤ {v}) (fun x hx y hy => ?_) (lt_of_le_of_ne le_sup_left fun e => hn ?_)
    · obtain ⟨a, ha, _, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
      obtain ⟨a', ha', _, hb', rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.1 hb'
      have h1 := sk v v
      have h3 : v ⬝ᵥ E *ᵥ v = 0 := by omega
      have h2 : a ⬝ᵥ E *ᵥ v = 0 := by rw [sk, w573381 a ha, neg_zero]
      simp only [add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
        hF a ha a' ha', h2, w573381 a' ha', h3, smul_zero, add_zero]
    · exact e.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  let φ : (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ F := (Matrix.toLinearMap₂' ℤ E).compl₂ F.subtype
  have hφ : ∀ x (y : F), φ x y = x ⬝ᵥ E *ᵥ y := fun x y => Matrix.toLinearMap₂'_apply' E x y
  obtain ⟨n, ⟨e₀⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) F
  obtain ⟨G, ⟨d⟩⟩ := Submodule.nonempty_basis_of_pid e₀.dualBasis (LinearMap.range φ)
  let c := d.equivFun.toLinearMap ∘ₗ φ.rangeRestrict
  have hc : Function.Surjective c := d.equivFun.surjective.comp φ.surjective_rangeRestrict
  have hk : ∀ x, c x = 0 ↔ x ∈ F := fun x => by
    have : c x = 0 ↔ φ x = 0 := by
      change d.equivFun (φ.rangeRestrict x) = 0 ↔ _
      rw [d.equivFun.map_eq_zero_iff, Subtype.ext_iff]; rfl
    rw [this]
    exact ⟨fun a => pp x fun y hy => by rw [← hφ x ⟨y, hy⟩, a]; rfl,
      fun a => LinearMap.ext fun y => by rw [hφ, hF x a y y.2]; rfl⟩
  have hC : ∀ x, LinearMap.toMatrix' c *ᵥ x = c x := fun x => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  choose f hf using fun j => hc (Pi.single j 1)
  refine ⟨G, LinearMap.toMatrix' c, (Matrix.of f)ᵀ, ?_, fun x => ?_⟩
  · ext i j
    change (LinearMap.toMatrix' c *ᵥ f j) i = _
    rw [hC, hf, one_apply, Pi.single_apply]
  · simp only [hC, hk]
    exact ⟨fun a y b => hF x a y b, pp x⟩

theorem w650489 (E E' : Matrix ι ι ℤ) (h : Eᵀ = -E) (hi : E' * E = 1) :
    ∃ (G : ℕ) (P : Matrix ι (Fin G ⊕ Fin G) ℤ) (P' : Matrix (Fin G ⊕ Fin G) ι ℤ),
      P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * E * P = J (Fin G) ℤ := by
  obtain ⟨G, C, f, hf, hk⟩ := w842263 E h
  obtain ⟨e, he⟩ : ∃ e : Matrix ι (Fin G) ℤ, eᵀ * E = -C :=
    ⟨(-(C * E'))ᵀ, by rw [transpose_transpose, Matrix.neg_mul, Matrix.mul_assoc, hi, Matrix.mul_one]⟩
  have ce : C * e = 0 := by
    ext i j
    refine congrFun ((hk fun k => e k j).2 fun y hy => ?_) i
    have : (eᵀ * E) *ᵥ y = 0 := by rw [he, neg_mulVec, hy, neg_zero]
    rw [← mulVec_mulVec] at this
    exact congrFun this j
  have w681963 : E * e = Cᵀ := by
    have := congrArg transpose he
    rwa [transpose_mul, transpose_transpose, h, Matrix.neg_mul, transpose_neg, neg_inj] at this
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin G) (Fin G) ℤ, fᵀ * E * f = T - Tᵀ := by
    have hs : (fᵀ * E * f)ᵀ = -(fᵀ * E * f) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, h, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    generalize fᵀ * E * f = S at hs
    refine ⟨Matrix.of fun i j => if i < j then S i j else 0, ?_⟩
    ext i j
    have h1 : S j i = -S i j := congrFun (congrFun hs i) j
    simp only [Matrix.sub_apply, transpose_apply, of_apply]
    rcases lt_trichotomy i j with a | rfl | a
    · simp [a, a.not_gt]
    · simp; omega
    · simp [a, a.not_gt, h1]
  obtain ⟨f', c1, c2⟩ : ∃ f' : Matrix ι (Fin G) ℤ, C * f' = 1 ∧ f'ᵀ * E * f' = 0 := by
    refine ⟨f - e * T, by rw [Matrix.mul_sub, hf, ← Matrix.mul_assoc, ce, Matrix.zero_mul, sub_zero], ?_⟩
    have a1 : fᵀ * E * (e * T) = T := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc fᵀ, w681963, ← transpose_mul, hf, transpose_one, Matrix.one_mul]
    have a2 : (e * T)ᵀ * E = -(Tᵀ * C) := by rw [transpose_mul, Matrix.mul_assoc, he, Matrix.mul_neg]
    rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, a2, Matrix.mul_sub, hT, a1, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.mul_sub, hf, ← Matrix.mul_assoc C, ce]
    simp
  have hP : (fromCols e f')ᵀ * E * fromCols e f' = J (Fin G) ℤ := by
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, he, c2, Matrix.neg_mul, Matrix.neg_mul, ce, c1,
      Matrix.mul_assoc, w681963, ← transpose_mul, c1, transpose_one, neg_zero, J]
  have h2 : -J (Fin G) ℤ * ((fromCols e f')ᵀ * E) * fromCols e f' = 1 := by
    rw [Matrix.mul_assoc, hP, Matrix.neg_mul, J_squared, neg_neg]
  refine ⟨G, _, _, ?_, h2, hP⟩
  have inj : ∀ x, ((fromCols e f')ᵀ * E) *ᵥ x = 0 → x = 0 := fun x hx => by
    rw [transpose_fromCols, fromRows_mul, fromRows_mulVec, he] at hx
    have x1 : C *ᵥ x = 0 := by
      have : (-C) *ᵥ x = 0 := funext fun i => congrFun hx (.inl i)
      rwa [neg_mulVec, neg_eq_zero] at this
    have w838305 : (f'ᵀ * E) *ᵥ x = 0 := funext fun i => congrFun hx (.inr i)
    have w862646 : E *ᵥ x = 0 := by
      refine dotProduct_eq_zero_iff.1 fun y => ?_
      have := (hk (y - f' *ᵥ C *ᵥ y)).1 (by rw [mulVec_sub, mulVec_mulVec, c1, one_mulVec, sub_self]) x x1
      rw [sub_dotProduct, ← vecMul_transpose f', ← dotProduct_mulVec, mulVec_mulVec, w838305, dotProduct_zero, sub_zero] at this
      rw [dotProduct_comm, this]
    rw [← one_mulVec x, ← hi, ← mulVec_mulVec, w862646, mulVec_zero]
  rw [← sub_eq_zero]
  ext i j
  refine congrFun (inj (fun k => (_ - 1 : Matrix ι ι ℤ) k j) (funext fun l => ?_)) i
  change (((fromCols e f')ᵀ * E) * (_ - 1 : Matrix ι ι ℤ)) l j = 0
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hP, ← Matrix.mul_assoc, Matrix.mul_neg, J_squared]
  simp

end w581521.w418758

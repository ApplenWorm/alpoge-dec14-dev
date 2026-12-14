import P.M85509
import P.M56236
import P.M30473

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w581521.L w581521.w260135 Polynomial
open Lie (w059037)
open scoped ComplexOrder
variable {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n} {m : ℕ} {ρ : w295602 D.n ℚ →ₗ[ℚ] w427199 m ℚ}

open scoped MatrixOrder in
theorem w027060 {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} (p : H.PosDef) : (w499812 H).PosDef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have u := p.det_pos.ne'
  rw [det_mul] at u
  rw [map_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← w903339]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit
    (((isUnit_iff_isUnit_det B).2 (right_ne_zero_of_mul u).isUnit).map w499812))
theorem w929834 (h : y ∈ D.X) : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h
theorem w076155 (x : w295602 D.n ℝ) : w178655 D.L y *ᵥ x = x + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x := by
  rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
theorem w310131 (h : D.w496948 U y) : ∀ x ∈ w398963 U, w178655 D.L y *ᵥ x ∈ w398963 U := fun x a => by
  rw [w076155]; exact add_mem a (Submodule.smul_mem _ _ (w922871 h.2.2 _ (w922871 h.2.2 x a)))
theorem w702100 (h : y ∈ D.X) {x : w295602 D.n ℝ} (n : x ≠ 0) : x ⬝ᵥ w825663 D.L ℝ *ᵥ w178655 D.L y *ᵥ x < 0 := by
  have := (w929834 h).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, neg_pos] at this
theorem w910817 (d : D.w107538 U = U) {K M : Type} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module ℝ M] [Module K M]
    [IsScalarTower ℝ K M] (f : w295602 D.n ℝ →ₗ[ℝ] M) {W : Submodule K M}
    (h : ∀ x ∈ w398963 U, ∀ z ∈ w398963 U, f (ad D.L ℝ x *ᵥ z) ∈ W) : ∀ x ∈ w398963 U, f x ∈ W := by
  refine (w934931 (W := (W.restrictScalars ℝ).comap f)).2 fun x a => ?_
  rw [← d] at a
  refine Submodule.span_le (p := (((W.restrictScalars ℝ).comap f).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℝ).compLeft _)).2 ?_ a
  rintro _ ⟨x, a, z, b, rfl⟩
  have := h _ (w663332 a) _ (w663332 b)
  rwa [w412362] at this
theorem w323419 (h : D.w496948 U y) (d : D.w107538 U = U) {z : w295602 D.n ℝ} (a : z ∈ w398963 U)
    (o : ∀ x ∈ w398963 U, ∀ x' ∈ w398963 U, (ad D.L ℝ x *ᵥ x') ⬝ᵥ w825663 D.L ℝ *ᵥ z = 0) : z = 0 := by_contra fun n => (w702100 h.1 n).ne (by
  rw [w198395]
  exact w910817 d ((dotProductBilin ℝ ℝ).flip (w825663 D.L ℝ *ᵥ z)) (W := (⊥ : Submodule ℝ ℝ)) o _ (w310131 h z a))
theorem w044009 (x : w295602 D.n ℝ) : w541791 ρ ℂ (v337716 x) = w499812 (w541791 ρ ℝ x) := w509512 ρ x
theorem w496653 (s : w060384 y U (w541791 ρ ℂ)) {x z : w295602 D.n ℝ} (a : x ∈ w398963 U) (b : z ∈ w398963 U) :
    w541791 ρ ℝ (ad D.L ℝ x *ᵥ z) = w541791 ρ ℝ x * w541791 ρ ℝ z - w541791 ρ ℝ z * w541791 ρ ℝ x := w768348 (by
  rw [← w044009, w807479, (s _ (w318149.2 a)).1 _ (w318149.2 b), map_sub, map_mul, map_mul, w044009, w044009])
variable (t : D.w496948 U y) (d : D.w107538 U = U) (s : w060384 y U (w541791 ρ ℂ)) (i : Set.InjOn (w541791 ρ ℂ) (v015092 U))
include t d s i
theorem v489398 (w : w006683) {v₀ : Fin m → ℂ}
    (c : Set.BijOn (fun A : w427199 m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (w541791 ρ ℂ '' v015092 U)) Set.univ) :
    ∃ H : w427199 m ℝ, H.PosDef ∧ ∀ x ∈ w398963 U, (w541791 ρ ℝ x)ᵀ * H = -(H * w541791 ρ ℝ (w178655 D.L y *ᵥ x)) := by
  have w501625 := (w929834 t.1).1
  have e : Algebra.adjoin ℂ (w541791 ρ ℂ '' v015092 U) = Algebra.adjoin ℂ (Set.range fun x : w398963 U => w499812 (w541791 ρ ℝ x)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · rintro _ ⟨x, a, rfl⟩
      refine w121806 (W := (Algebra.adjoin ℂ (Set.range fun x : w398963 U => w499812 (w541791 ρ ℝ x))).toSubmodule.comap (w541791 ρ ℂ))
        (fun x a => Algebra.subset_adjoin ?_) a
      exact ⟨⟨_, w663332 a⟩, (w044009 _).symm⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨_, w318149.2 x.2, w044009 _⟩
  rw [e] at c
  obtain ⟨β, hβ⟩ : ∃ β : w398963 U →ₗ[ℝ] w398963 U →ₗ[ℝ] w398963 U, ∀ x z, (β x z).1 = ad D.L ℝ x *ᵥ z :=
    ⟨LinearMap.mk₂ ℝ (fun x z => ⟨_, w383338 t.2.1 x x.2 z z.2⟩)
      (fun x x' z => Subtype.ext (by simp only [w059037, Submodule.coe_add, w512220, add_mulVec]))
      (fun c x z => Subtype.ext (by simp only [w059037, Submodule.coe_smul, w758509, smul_mulVec]))
      (fun _ _ _ => Subtype.ext (by simp only [w059037, Submodule.coe_add, mulVec_add]))
      fun _ _ _ => Subtype.ext (by simp only [w059037, Submodule.coe_smul, mulVec_smul]), fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : w398963 U →ₗ[ℝ] w398963 U, ∀ x, (θ x).1 = w178655 D.L y *ᵥ x :=
    ⟨(w178655 D.L y).mulVecLin.restrict (w310131 t), fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : LinearMap.BilinForm ℝ (w398963 U), ∀ x z, κ x z = x.1 ⬝ᵥ w825663 D.L ℝ *ᵥ z :=
    ⟨(Matrix.toBilin' (w825663 D.L ℝ)).restrict _, fun x z => Matrix.toBilin'_apply' _ x.1 z.1⟩
  obtain ⟨H, p, h⟩ := w791193 w β θ κ (w541791 ρ ℝ ∘ₗ (w398963 U).subtype) (v₀ := v₀)
    (fun x z => Subtype.ext (by rw [Submodule.coe_neg, hβ, hβ, w605519]))
    (fun x => Subtype.ext (by rw [hθ, hθ, mulVec_mulVec, w310680 w501625, one_mulVec]))
    (fun x z => Subtype.ext (by rw [hθ, hβ, hβ, hθ, hθ, (w582246 w501625).w059037])) (fun x z => by rw [hκ, hκ, w198395])
    (fun x z u => by rw [hκ, hκ, hβ, hβ, w519622, w605519 u.1, neg_dotProduct, w198395])
    (fun x z => by
      simp only [hκ, hθ, w076155, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        w519622, neg_neg])
    (fun x n => by rw [hκ, hθ]; exact w702100 t.1 fun o => n (Subtype.ext o))
    (fun z o => Subtype.ext (w323419 t d z.2 fun x a x' b => by rw [← o ⟨x, a⟩ ⟨x', b⟩, hκ, hβ]))
    (fun x z o => Subtype.ext (funext fun k => ofReal_injective (congrFun (i (w318149.2 x.2) (w318149.2 z.2) (by
      rw [w044009, w044009]; exact congrArg w499812 o)) k)))
    (fun x z => (congrArg _ (hβ x z)).trans (w496653 s x.2 z.2)) (fun v => c.2.2 trivial)
    fun a m o => c.2.1 m (zero_mem _) (o.trans (zero_mulVec _).symm)
  exact ⟨H, p, fun x a => (h ⟨x, a⟩).trans (by rw [← hθ ⟨x, a⟩]; rfl)⟩
theorem v484508 {H : w427199 m ℝ} (p : H.PosDef) (h : ∀ x ∈ w398963 U, (w541791 ρ ℝ x)ᵀ * H = -(H * w541791 ρ ℝ (w178655 D.L y *ᵥ x)))
    {a : w295602 D.n ℝ} (a1 : a ∈ w398963 U) (a2 : ∀ x ∈ w398963 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) :
    ∃ r : ℝ[X], ∀ J, J = w541791 ρ ℝ a * aeval (w541791 ρ ℝ a * w541791 ρ ℝ a) r → J * J * J = -J ∧
      ∀ x ∈ w398963 U ⊓ D.pp y, J * w541791 ρ ℝ x = w541791 ρ ℝ (ad D.L ℝ y *ᵥ x) ∧ w541791 ρ ℝ x * J = -w541791 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  have w032096 := w318149.2 a1
  have a3 : ∀ z ∈ v015092 U, w059037 D.L ℂ (v337716 a) z = D.w046811 y *ᵥ z := w121806 (W := LinearMap.eqLocus (ad D.L ℂ (v337716 a)).mulVecLin
    (D.w046811 y).mulVecLin) fun x b => (w807479 _ _).symm.trans ((congrArg v337716 (a2 _ (w663332 b))).trans (w807479 _ _))
  have m : ∀ z ∈ v015092 U, -I • D.w046811 y *ᵥ z ∈ v015092 U := fun z b => Submodule.smul_mem _ _ (a3 z b ▸ w181186 t.2.1 _ w032096 z b)
  have k : ∀ z ∈ v015092 U, -I • w541791 ρ ℂ (v337716 a) * w541791 ρ ℂ z - w541791 ρ ℂ z * -I • w541791 ρ ℂ (v337716 a) = w541791 ρ ℂ (-I • D.w046811 y *ᵥ z) :=
    fun z b => by rw [map_smul, ← a3 z b, (s _ w032096).1 z b, smul_sub, smul_mul_assoc, mul_smul_comm]
  have h' : ∀ x ∈ w398963 U, (w541791 ρ ℂ (v337716 x))ᴴ * w499812 H = w499812 H * w541791 ρ ℂ (-v337716 (w178655 D.L y *ᵥ x)) := fun x b => by
    rw [map_neg, w044009, w044009, w903339, ← map_mul, h x b, map_neg, map_mul, mul_neg]
  obtain ⟨r, hr⟩ := w524161 (μ := -I • w541791 ρ ℂ (v337716 a)) (𝔘 := (v015092 U).map (w541791 ρ ℂ)) (H := w499812 H) (by
      rintro _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩; exact ⟨_, w181186 t.2.1 x b z c, (s x b).1 z c⟩)
    (Submodule.smul_mem _ _ (by
      rw [w044009]
      refine w910817 d (w499812.toLinearMap ∘ₗ w541791 ρ ℝ) (fun x b z c => Submodule.subset_span ?_) a a1
      exact ⟨_, ⟨_, w318149.2 b, rfl⟩, _, ⟨_, w318149.2 c, rfl⟩, by
        rw [← (s _ (w318149.2 b)).1 _ (w318149.2 c), ← w807479]; exact w044009 _⟩))
    (by
      rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
      rw [k x b, k _ (m x b), k _ (m _ (m x b))]
      have : D.w046811 y *ᵥ D.w046811 y *ᵥ D.w046811 y *ᵥ x = -(D.w046811 y *ᵥ x) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', w063846.w046811, w178239 (w929834 t.1), neg_mulVec]
      simp only [mulVec_smul, this]
      congr 1; match_scalars; linear_combination I * I_mul_I)
    (by
      rintro _ ⟨x, b, rfl⟩ c c1 e
      rw [k x b, ← map_smul] at e
      rw [← pow_two]
      refine (s x b).2 (w841394 c1 ?_) (.refl ℂ)
      rw [mul_smul, ← i (m x b) (Submodule.smul_mem _ _ b) e, smul_smul]; simp)
    (w027060 p)
    (by
      rw [conjTranspose_smul, smul_mul_assoc, h' a a1, w076155, ← a2 a a1, w567354, mulVec_zero, smul_zero, add_zero]
      simp)
    (by
      rintro _ ⟨x, b, rfl⟩
      induction b using Submodule.span_induction with
      | mem _ b =>
        obtain ⟨x, b, rfl⟩ := b
        exact ⟨_, ⟨_, neg_mem (w318149.2 (w310131 t _ (w663332 b))), rfl⟩, h' _ (w663332 b)⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ p q =>
        obtain ⟨Y, p, p'⟩ := p
        obtain ⟨Z, q, q'⟩ := q
        exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, add_mul, p', q', mul_add]⟩
      | smul c _ _ p =>
        obtain ⟨Y, p, p'⟩ := p
        exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, smul_mul_assoc, p', mul_smul_comm]⟩)
  refine ⟨r, fun J w513829 => ?_⟩
  obtain ⟨w630743, w367541⟩ := hr (w499812 J) (by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, w044009, w513829, map_mul, ← aeval_algHom_apply, map_mul])
  refine ⟨w768348 (by simpa only [map_mul, map_neg] using w630743), fun x b => ?_⟩
  have w030712 := fun (c : ℝ) (c1 : c = 1 ∨ c = -1) => by
    have o := sub_mem (w318149.2 b.1) (Submodule.smul_mem _ (I * c) (w318149.2 (w922871 t.2.2 x b.1)))
    exact w367541 _ ⟨_, o, rfl⟩ c c1 (by
      rw [k _ o, ← map_smul, w063846.w046811, mulVec_sub, mulVec_smul, w108612, ← w801708, ← w801708, w769347 t.1 b.2,
        show v337716 (-x) = -v337716 x from funext fun _ => ofReal_neg _]
      congr 1
      rcases c1 with rfl | rfl <;> match_scalars <;> simp)
  obtain ⟨p1, p2⟩ := w030712 1 (.inl rfl)
  obtain ⟨w087246, w105579⟩ := w030712 (-1) (.inr rfl)
  simp only [map_sub, map_smul, w044009, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ofReal_one, ofReal_neg, mul_one,
    mul_neg, smul_sub, smul_smul, neg_mul, I_mul_I, neg_neg] at p1 p2 w087246 w105579
  constructor <;> apply w768348 <;> simp only [map_mul, map_neg]
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p1 + (2 : ℂ)⁻¹ • w087246
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p2 + (2 : ℂ)⁻¹ • w105579

end w581521.w418758

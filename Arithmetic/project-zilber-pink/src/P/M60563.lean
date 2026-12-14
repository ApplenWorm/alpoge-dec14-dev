import P.M43548
import P.M21919
import P.M95035
import P.M70851
import P.M20678

set_option autoImplicit false
noncomputable section
namespace w175273.w129794
open Matrix Complex w581521 w581521.w747705 Filter Topology
section
variable {D : w063846} {y₀ y : w295602 D.n ℝ} (ch : N.w722121) (w109143 : N.w781405)
theorem w411004 : D.pm y *ᵥ v337716 y = 0 := (w823051 y).pm (by simp)
theorem w795199 : D.co y y = 0 := by rw [w063846.co, w411004, mulVec_zero, smul_zero]
theorem w529991 (hc : Lie.w725101) (co : Lie.w264051) (h : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  obtain ⟨a, b, -⟩ := hc _ _ y (w372124 h)
  obtain ⟨e, -, c⟩ := co D y h
  rw [← e, ← a.image_eq, Set.image_image, Set.image_congr fun b m => (c b m).1]
  refine b.is_linear_image ⟨fun u v => funext fun i => ?_, fun t u => funext fun i => ?_⟩ <;>
    simp [Lie.w596062, Lie.w059037, v337716, mulVec_add, mulVec_smul] <;> ring
include ch
theorem w799565 (h : y₀ ∈ D.X) (h' : y ∈ D.X) : D.pm y₀ *ᵥ D.co y₀ y = D.co y₀ y ∧
    ∀ᶠ ξ in 𝓝 (D.co y₀ y), D.pm y₀ *ᵥ ξ = ξ → ξ ∈ D.co y₀ '' D.X :=
  let k := ((ch D).1 y₀ h).2 y h'
  ⟨k.1, eventually_nhdsWithin_iff.1 (k.2.2.2 _ self_mem_nhdsWithin)⟩
include w109143
theorem w364310 (h : y ∈ D.X) : D.X.InjOn (D.co y) := fun _ a u b e =>
  (((w109143 D).2.2 y h).2.2.2 _ u (w667821 ch w109143 h b).2.1 (w667821 ch w109143 h b).2.2).1 _ (e ▸ (w667821 ch w109143 h a).2.2)
theorem w350962 (h₀ : y₀ ∈ D.X) (h : y ∈ D.X) {A ι : Type} {S : Set A} {c : A → ι → ℂ} {p : A → w295602 D.n ℝ} (m : ∀ z ∈ S, p z ∈ D.X)
    (r : w829812 (v343061 S c) fun z => D.co y₀ (p z)) : w829812 (v343061 S c) fun z => D.co y (p z) := by
  have r1 : w829812 (v343061 S c) fun z => ad D.L ℂ (-D.co y₀ (p z)) := r.v957874 (w447472 D.L ℂ ∘ₗ (-LinearMap.id))
  have r2 : w829812 (v343061 S c) fun z => D.e2 (-D.co y₀ (p z)) := by
    simp only [w063846.e2, sq]
    exact ((w829812.const 1).add r1).add ((r1.w747341 r1 (LinearMap.mul ℂ _)).v957874 ((2 : ℂ)⁻¹ • LinearMap.id))
  refine .solve ((r2.v957874 (LinearMap.mulRight ℂ (D.pm y) ∘ₗ LinearMap.mulLeft ℂ (D.pm y₀))).add (.const ((1 - D.pm y₀) * (1 - D.pm y))))
    ((r2.w747341 (.const (v337716 y)) toLin'.toLinearMap).v957874 (I • (D.pm y₀).mulVecLin)) fun z a => ?_
  replace a := m z a
  generalize p z = u at a
  obtain ⟨w247127, a1, t1⟩ := w667821 ch w109143 h₀ a
  obtain ⟨w187560, -, t2⟩ := w667821 ch w109143 h a
  obtain ⟨f1, f2⟩ := w142278 h₀ w247127 a1 t1
  have i0 := (L.w978733 h₀).1
  have i := (L.w978733 h).1
  have k := fun u a => (((ch D).1 y h).2 u a).2.2.1
  change (D.pm y₀ * _ * D.pm y + _).det ≠ 0 ∧ (D.pm y₀ * _ * D.pm y + _) *ᵥ _ = I • D.pm y₀ *ᵥ _ *ᵥ v337716 y
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨v, z, e⟩ := exists_mulVec_eq_zero_iff.2 e
    have e1 := congrArg (D.pm y₀ *ᵥ ·) e
    simp only [mulVec_mulVec, mul_add, ← mul_assoc, mul_sub, i0, mul_one, sub_self, zero_mul, add_zero, mulVec_zero] at e1
    rw [← mulVec_mulVec, ← mulVec_mulVec] at e1
    have e2 : D.pm y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (k u a) (by
      rw [mulVec_mulVec, add_mul, mul_assoc, mul_assoc, sub_mul 1 (D.pm y), one_mul, i, sub_self, mul_zero, add_zero, ← mulVec_mulVec, f2 _ e1])
    refine z (eq_zero_of_mulVec_eq_zero (k y₀ h₀) ?_)
    rw [add_mulVec, ← mulVec_mulVec, e2, mulVec_zero] at e ⊢
    exact e
  · have e1 := (f1 _ (t1.2 ▸ w624273 a _)).pm rfl
    have e2 := (f1 _ (t2.2 ▸ w624273 a _)).pm rfl
    rw [mulVec_sub, mulVec_mulVec (v337716 y₀), (w116488 h₀ w247127).1, one_mulVec, mulVec_sub, w411004, sub_zero] at e1
    rw [w564451 w187560, mulVec_sub, mulVec_sub, e1, zero_sub, neg_eq_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at e2
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), (w799565 ch h a).1, one_mulVec, sub_self,
      mulVec_zero, add_zero, eq_neg_of_add_eq_zero_left e2, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
end

section
open w810138 (w300491 v460876 w499241 w073643 w199037 w040329 toC)
open w234091.w236753
variable {g : ℕ} {D : w063846} {b : Fin D.n → v460876 g ℤ} {π : w300491 g → w295602 D.n ℝ} (h : w558391 D b π) {τ τ' Y : w300491 g} {a : w295602 D.n ℂ} {c : ℂ}
include h
theorem w883131 (t : τ ∈ w499241 g) : toC (w040329 τ) = (2 : ℂ) • v153280 ℂ b (v337716 (π τ)) := by
  rw [h.w040329 τ t, ← map_smul, ← map_smul, toC]
  exact (w230028 ofRealHom _).trans (congrArg _ (funext fun i => by simp [v337716]))
theorem v407508 (l1 : w810138.v804937) (t : τ ∈ w499241 g) (w : w654877 (π τ) c a) {B : Matrix (w810138.w613553 g) (Fin g) ℂ} (e : toC (w040329 τ) * B = c • B)
    (c2 : c * c = -1) : v153280 ℂ b a * B = 0 := by
  have j : toC (w040329 τ) * toC (w040329 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ t).1
    rwa [map_mul, map_neg, map_one] at this
  have k : toC (w040329 τ) * v153280 ℂ b a = v153280 ℂ b a * toC (w040329 τ) + (2 * c) • v153280 ℂ b a := by
    rw [mul_smul, ← map_smul _ c, ← w, w063846.w046811, h.tov574918.w059037, w883131 h t, smul_mul_assoc, mul_smul_comm, smul_sub, add_sub_cancel]
  have k' : toC (w040329 τ) * (v153280 ℂ b a * B) = (3 * c) • (v153280 ℂ b a * B) := by
    rw [← Matrix.mul_assoc, k, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
    congr 1; ring
  have : toC (w040329 τ) * (toC (w040329 τ) * (v153280 ℂ b a * B)) = (3 * c) • (3 * c) • (v153280 ℂ b a * B) := by rw [k', Matrix.mul_smul, k']
  rw [← Matrix.mul_assoc, j, Matrix.neg_mul, Matrix.one_mul, smul_smul, ← neg_one_smul ℂ, ← sub_eq_zero, ← sub_smul,
    show -1 - 3 * c * (3 * c) = 8 by linear_combination -9 * c2] at this
  exact (smul_eq_zero.1 this).resolve_left (by norm_num)
theorem w622782 (l1 : w810138.v804937) (w568345 : w810138.w939296) (ch : N.w722121) (w109143 : N.w781405) (t : τ ∈ w499241 g) : ∃ Λ : w300491 g →ₗ[ℂ] w295602 D.n ℂ,
    ∀ τ' ∈ w499241 g, ∀ Y, τ' * (1 + Y) = τ + w199037 τ * Y → D.co (π τ) (π τ') = Λ Y := by
  obtain ⟨e1, e2, -⟩ := v805736.w418758.w046573 t
  have c2 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  let V := Module.End.eigenspace (D.w046811 (π τ)).mulVecLin (-I)
  obtain ⟨l, hl⟩ := (mulRightLinearMap _ ℂ (w073643 τ) ∘ₗ v153280 ℂ b ∘ₗ V.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun a e => Subtype.ext (h.tov574918.w843041 (by
      have e' := v407508 h l1 t (Module.End.mem_eigenspace_iff.1 a.2) e2 c2
      change v153280 ℂ b a * w073643 τ = 0 at e
      obtain ⟨d1, d2, d3, -⟩ := w568345 g τ t
      have d := (d2 _ (d1 τ t).1).2.2
      rw [d3, add_zero, ← isUnit_iff_ne_zero, isUnit_nonsing_inv_det_iff] at d
      rw [← fromCols_toCols (v153280 ℂ b a)] at e e' ⊢
      rw [w073643, fromCols_mul_fromRows, Matrix.mul_one] at e e'
      have z : (v153280 ℂ b a).toCols₁ = 0 := by
        rw [← mul_nonsing_inv_cancel_right _ (toCols₁ _) d, Matrix.mul_sub, eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e',
          sub_self, Matrix.zero_mul]
      rw [z, Matrix.zero_mul, zero_add] at e
      rw [z, e, fromCols_zero]
      exact (map_zero _).symm)))
  refine ⟨V.subtype ∘ₗ l ∘ₗ mulLeftLinearMap _ ℂ (w073643 (w199037 τ)), fun τ' t' Y e => ?_⟩
  obtain ⟨w, -, s⟩ := w667821 ch w109143 (h.bij.mapsTo t) (h.bij.mapsTo t')
  have k := v407508 h l1 t' (s.2 ▸ w624273 s.1 _) (v805736.w418758.w046573 t').1 I_mul_I
  have o : w073643 τ' * (1 + Y) = w073643 τ + w073643 (w199037 τ) * Y := by
    rw [w073643, w073643, w073643, fromRows_mul, fromRows_mul, e, Matrix.one_mul, Matrix.one_mul]
    ext (i | i) j <;> rfl
  refine (congrArg V.subtype (LinearMap.congr_fun hl ⟨_, Module.End.mem_eigenspace_iff.2 w⟩)).symm.trans (congrArg (V.subtype ∘ₗ l) ?_)
  replace k := congrArg (fun B : Matrix (w810138.w613553 g) (Fin g) ℂ => ((2 : ℂ) • B) * (1 + Y)) k
  simp only [w564451 w, map_sub, map_add, map_smul, ← Matrix.smul_mul, smul_sub, smul_add, ← w883131 h t, ← w883131 h t'] at k
  rw [Matrix.sub_mul, (v805736.w418758.w046573 t').1, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, o] at k
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, e1, e2, v407508 h l1 t w e2 c2, Matrix.zero_mul] at k
  change v153280 ℂ b (D.co (π τ) (π τ')) * w073643 τ = w073643 (w199037 τ) * Y
  refine smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  beta_reduce
  linear_combination (norm := module) -k
end
end w175273.w129794

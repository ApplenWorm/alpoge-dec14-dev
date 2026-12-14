import P.M28003
import P.M62452

namespace w595962

open w242173.K w242173.K.w561525 Matrix w123946

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : V (Fin h)}

theorem w274526 (hW : w421579 W) (r₀ : r ≠ 0) : ∃ c : w529675 (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → V (Fin h)) B δ, ∑ j, A j = r • B → ∑ j, β j = r • δ →
      (r : ℂ) ^ h * ∏ j, v159054 1 (β j) (w385834 W) (A j) =
        ∑ b, ex (c b) * ex ((-r : ℤ) * sym (v749107 b) δ) * ∏ j, v159054 1 (β j - δ + v749107 b) (w385834 W) (A j - B) := by
  obtain ⟨c, hc⟩ := (w603196 hW r₀).w833144
  have dense : DenseRange (v382633 : w811617 (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  have cont := hW.w499379.v887515
  have real (a : Fin (2 * r) → V (Fin h)) : (r : ℂ) ^ h * ∏ i, w385834 W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (v749107 b) (∑ j, a j)) * ∏ i, w385834 W (a i + v749107 b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold ex sym
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (v382633 : w811617 (Fin h) → V (Fin h)) w519803
    have sum : v382633 (∑ j, a j) = ∑ j, v382633 (a j) := map_sum ρ _ _
    have sub (u v) : v382633 (u - v) = v382633 u - v382633 v := map_sub ρ u v
    have form (u v : w811617 (Fin h)) : ((w419095 u v : ℚ) : ℂ) = sym (v382633 u) (v382633 v) := by rw [w591926, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, w610950, sum, w519803, w485553, Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ w513829 A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq w513829).symm
  have s₁ (A : J → V (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, w513829]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => w385834 W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j => w385834 W (A j - B + (β j - δ) + v749107 (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [v159054, Finset.prod_mul_distrib, ← w087220, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← w958366, ← w958366, ← w958366]
  congr 2
  let σ := LinearMap.mk₂ ℝ (sym : V (Fin h) → _) w728276 (fun t a b => w370283 a b t) w668331
    fun t a b => w542873 a b t
  have : ∑ j, σ (β j) (A j) + σ (v749107 b) ((r : ℝ) • -(B + δ)) = -r * σ (v749107 b) δ + ∑ j, σ (β j - δ + v749107 b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul, map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, w513829]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def w324497 (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ V (Fin h) :=
  .mk' (v422919 k) fun a b => by rw [v422919, w240570, smul_add, v422919, v422919]

theorem w414211 (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) : v422919 (r * k) (k • l) = v422919 r l := by
  rw [v422919, ← natCast_zsmul, w586524, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), v422919]

theorem w485437 (l) : w512159 W κ k (-z) l = w512159 W κ k z (-l) := by
  rw [w512159, w512159, show v422919 k (-l) = -v422919 k l from map_neg (w324497 h k) l, v159054, v159054,
    ← w932225, neg_add, neg_neg, w129431, w985354, w985354, neg_neg, w129431]

namespace v377743

theorem v020430 (b : v377743 r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * w512159 W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ := b.v066753 (x := v422919 (r * k) l) (w899225 (w103710 l) (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [w512159, show v422919 _ (l + k • p) = v422919 _ l + v422919 _ (k • p) from map_add (w324497 h _) _ _,
    w414211 k₀, v159054, w313575, zero_add]
  simpa [w287139] using e

theorem w076282 (b : v377743 r W κ R) (hW : w421579 W) (r₀ : r ≠ 0) (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → V (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i, m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : w529675 (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, w512159 W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i, w512159 W κ (r * k) (A i - B) (l i - d + k • up c) ^ m i := by
  obtain ⟨c, hc⟩ := w274526 hW r₀
  let t := w324497 h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : w529675 (Fin h) r) (i) : v422919 (r * k) (l i - d + k • up c) = t (l i) - t d + v749107 c := by
    rw [w971033, ← map_sub, ← v422919, ← show t (k • up c) = _ from w414211 k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a => mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.w110785 (w221882 a)
    (w899225 (w103710 d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [w512159, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i, κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end v377743

end w595962

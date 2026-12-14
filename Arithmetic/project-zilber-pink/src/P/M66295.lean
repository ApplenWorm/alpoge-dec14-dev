import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w256058
open Matrix Polynomial
variable {n p : ℕ}

theorem nz (hp : p.Prime) {a : ℤ} (h : ¬ (p : ℤ) ∣ a) (X : Matrix (Fin n) (Fin n) ℤ) : ¬ (p : ℤ) ∣ (a • 1 + (p : ℤ) • X).det := fun d => by
  have := Fact.mk hp
  have e := (Int.castRingHom (ZMod p)).map_det (a • 1 + (p : ℤ) • X)
  rw [eq_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d, map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod p) (p : ℤ),
    ← Int.cast_smul_eq_zsmul (ZMod p) a, Int.cast_natCast, ZMod.natCast_self, zero_smul, add_zero, det_smul, det_one, mul_one] at e
  exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 (pow_eq_zero_iff'.1 e.symm).1)
theorem w221963 (hp : p.Prime) (m : ℕ) : 0 < m → ∀ G D : Matrix (Fin n) (Fin n) ℤ, Commute G D → (Int.castRingHom (ZMod (p ^ 2))).mapMatrix G = 1 →
    (Int.castRingHom (ZMod (p ^ 2))).mapMatrix D = 1 → ∃ S : Matrix (Fin n) (Fin n) ℤ, S.det ≠ 0 ∧ S * (G - D) = G ^ m - D ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro m0 G D c g d
  have k : ∀ m : ℕ, ∃ X : Matrix (Fin n) (Fin n) ℤ, ((m : ℤ) • 1 + (p : ℤ) • (p : ℤ) • X) * (G - D) = G ^ m - D ^ m := fun m => by
    have : (Int.castRingHom (ZMod (p ^ 2))).mapMatrix (∑ i ∈ Finset.range m, G ^ i * D ^ (m - 1 - i) - (m : ℤ) • 1) = 0 := by
      simp only [map_sub, map_sum, map_mul, map_pow, g, d, map_zsmul, map_one]; simp
    choose X e using fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ this i j)
    refine ⟨of X, Eq.trans (congrArg (· * _) (add_eq_of_eq_sub' (Matrix.ext fun i j => ?_))) (c.geom_sum₂_mul m)⟩
    rw [e]; simp [sq, mul_assoc]
  by_cases h : p ∣ m
  · obtain ⟨m, rfl⟩ := h
    obtain ⟨S, a, b⟩ := ih m (lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left m0) hp.one_lt) (Nat.pos_of_mul_pos_left m0) _ _ (c.pow_pow p p)
      (by rw [map_pow, g, one_pow]) (by rw [map_pow, d, one_pow])
    obtain ⟨X, e⟩ := k p
    refine ⟨S * _, ?_, by rw [mul_assoc, e, b, pow_mul, pow_mul]⟩
    rw [det_mul, ← smul_add, det_smul]
    exact mul_ne_zero a (mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.2 hp.ne_zero)) fun z =>
      nz hp (a := 1) (Nat.prime_iff_prime_int.1 hp).not_dvd_one X (by rw [one_smul, z]; exact dvd_zero _))
  · obtain ⟨X, e⟩ := k m
    exact ⟨_, fun z => nz hp (mt Int.natCast_dvd_natCast.1 h) _ (z ▸ dvd_zero _), e⟩
theorem w861939 (T : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin n) ℚ[X]) {c : ℚ} (hc : c ≠ 0) (h0 : B.map (evalRingHom 0) = c • T) :
    ∃ f : ℚ[X], f ≠ 0 ∧ ∀ z, f.eval z ≠ 0 → (∀ b, T *ᵥ b = 0 → B.map (evalRingHom z) *ᵥ b = 0) →
      ∀ a, B.map (evalRingHom z) *ᵥ a = 0 → T *ᵥ a = 0 := by
  obtain ⟨g, hg⟩ := T.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective T.mulVecLin.range_rangeRestrict
  obtain ⟨l, hl⟩ := g.exists_extend
  obtain ⟨Y, e⟩ : ∃ Y : Matrix (Fin n) (Fin n) ℚ, ∀ a, T *ᵥ Y *ᵥ T *ᵥ a = T *ᵥ a := ⟨LinearMap.toMatrix' l, fun a => by
    rw [LinearMap.toMatrix'_mulVec, show l (T *ᵥ a) = _ from LinearMap.congr_fun hl ⟨_, a, rfl⟩]
    exact congrArg Subtype.val (LinearMap.congr_fun hg _)⟩
  have v : ∀ z, (Y.map C * B + (c • (1 - Y * T)).map C).det.eval z = (Y * B.map (evalRingHom z) + c • (1 - Y * T)).det := fun z => by
    rw [← coe_evalRingHom, RingHom.map_det, map_add, map_mul]
    congr 3 <;> exact Matrix.ext fun _ _ => eval_C
  refine ⟨(Y.map C * B + (c • (1 - Y * T)).map C).det, fun t => pow_ne_zero n hc (by have := v 0; rw [t, h0] at this; simpa [smul_sub] using this.symm), fun z t k a h => ?_⟩
  have := k (a - Y *ᵥ T *ᵥ a) (by rw [mulVec_sub, e, sub_self])
  rw [mulVec_sub, h, zero_sub, neg_eq_zero] at this
  rw [← e, eq_zero_of_mulVec_eq_zero (v z ▸ t) (v := Y *ᵥ T *ᵥ a) (by
    simp only [add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, this, e, mulVec_zero, sub_self, smul_zero, add_zero]), mulVec_zero]
theorem w727134 (hp : p.Prime) {G : Matrix (Fin n) (Fin n) ℤ[X]} {q : ℤ[X]} {T : Matrix (Fin n) (Fin n) ℤ} {c : ℤ} (hc : c ≠ 0) (q0 : q.coeff 0 ≠ 0)
    (w271445 : G.map (·.coeff 0) = q.coeff 0 • 1) (w630743 : G.map (·.coeff 1) = q.coeff 1 • 1 + c • T) : ∃ (z : ℚ) (N : ℕ), aeval z q ≠ 0 ∧
    N.Coprime p ∧ 0 < N ∧ ∀ α : Matrix (Fin n) (Fin n) ℚ, α = (aeval z q)⁻¹ • G.map (aeval z) → α * α⁻¹ = 1 ∧
      (∃ A : Matrix _ _ ℤ, A.map Int.cast = (N : ℚ) • α) ∧ (∃ A : Matrix _ _ ℤ, A.map Int.cast = (N : ℚ) • α⁻¹) ∧
      ((∀ b, T.map Int.cast *ᵥ b = 0 → α *ᵥ b = b) → ∀ m, 0 < m → ∀ a, α ^ m *ᵥ a = a ↔ T.map Int.cast *ᵥ a = 0) := by
  let κ := Int.castRingHom ℚ
  have x : ∀ (f : ℤ[X]) (z : ℤ), aeval (z : ℚ) f = (f.coeff 0 + z * f.divX.eval z : ℤ) := fun f z => by
    rw [show aeval (z : ℚ) f = ((f.eval z : ℤ) : ℚ) from aeval_algebraMap_apply_eq_algebraMap_eval z f]
    conv_lhs => rw [← f.X_mul_divX_add]
    simp [add_comm]
  obtain ⟨f, w085608, hf⟩ := w861939 (T.map κ) ((G.map divX - q.divX • 1).map (mapRingHom κ)) (Int.cast_ne_zero.2 hc) (Matrix.ext fun i j => by
    have : (G i j).coeff 1 = q.coeff 1 * (1 : Matrix _ _ ℤ) i j + c * T i j := congrFun₂ w630743 i j
    by_cases e : i = j <;> simp_all [← coeff_zero_eq_eval_zero, κ, one_apply])
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (X * f).eval ((q.coeff 0 * (p * (p * w)) : ℤ) : ℚ) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero X_ne_zero w085608 (eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (fun a b e => by
      simpa [q0, hp.ne_zero] using e) h))
  generalize hz : q.coeff 0 * (p * (p * w)) = z at hw
  rw [eval_mul, eval_X] at hw
  let G' : Matrix (Fin n) (Fin n) ℤ := (1 : ℤ) • 1 + (p : ℤ) • G.map fun f => p * (w * f.divX.eval z)
  have w269027 : ∀ i j, G' i j = 1 * (1 : Matrix _ _ ℤ) i j + p * (p * (w * (G i j).divX.eval z)) := fun _ _ => rfl
  let d : ℤ := 1 + p * (p * (w * q.divX.eval z))
  have pp := Nat.prime_iff_prime_int.1 hp
  have d1 : ¬ (p : ℤ) ∣ d * G'.det := fun h => (pp.dvd_or_dvd h).elim (fun h => pp.not_dvd_one ((dvd_add_left (dvd_mul_right _ _)).1 h))
    (nz hp pp.not_dvd_one _)
  have d0 : (d : ℚ) * (G'.map κ).det ≠ 0 := fun t => d1 (by
    rw [show d * G'.det = 0 from Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, Int.cast_zero, ← t]; exact congrArg _ (κ.map_det G'))]
    exact dvd_zero _)
  have d2 := left_ne_zero_of_mul d0
  have d3 := (right_ne_zero_of_mul d0).isUnit
  have e1 : aeval (z : ℚ) q = q.coeff 0 * d := by rw [x]; nth_rw 1 [← hz]; simp only [d]; push_cast; ring
  have w087246 : ((q.coeff 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 q0
  have e2 : G.map (aeval (z : ℚ)) = ((q.coeff 0 : ℤ) : ℚ) • G'.map κ := Matrix.ext fun i j => by
    rw [map_apply, x, show (G i j).coeff 0 = _ from congrFun₂ w271445 i j]; nth_rw 1 [← hz]; simp [w269027, κ]; ring
  have w694113 : ((q.coeff 0 : ℤ) : ℚ) • (G'.map κ - (d : ℚ) • 1) = (z : ℚ) • ((G.map divX - q.divX • 1).map (mapRingHom κ)).map (evalRingHom (z : ℚ)) :=
    Matrix.ext fun i j => by
      nth_rw 1 [← hz]
      by_cases e : i = j <;> simp [w269027, d, κ, e, eval_intCast_map] <;> ring
  have w033666 : ∀ b, G'.map κ *ᵥ b = (d : ℚ) • b ↔ ((G.map divX - q.divX • 1).map (mapRingHom κ)).map (evalRingHom (z : ℚ)) *ᵥ b = 0 := fun b => by
    rw [← smul_eq_zero_iff_right (left_ne_zero_of_mul hw), ← smul_mulVec, ← w694113, smul_mulVec, smul_eq_zero_iff_right w087246, sub_mulVec, smul_mulVec,
      one_mulVec, sub_eq_zero]
  refine ⟨z, (d * G'.det).natAbs, e1 ▸ mul_ne_zero w087246 d2, ((Nat.Prime.coprime_iff_not_dvd hp).2 (mt Int.natCast_dvd.2 d1)).symm,
    Int.natAbs_pos.2 fun t => d1 (t ▸ dvd_zero _), fun α h => ?_⟩
  rw [e1, e2, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ w087246, one_mul] at h
  have i : α * ((d : ℚ) • (G'.map κ)⁻¹) = 1 := by rw [h, smul_mul_smul_comm, inv_mul_cancel₀ d2, one_smul, mul_nonsing_inv _ d3]
  have s : (((d * G'.det).natAbs : ℕ) : ℚ) = (d * G'.det).sign * (d * (G'.map κ).det) := by
    rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, Int.cast_mul]; exact congrArg (fun x => _ * (_ * x)) (κ.map_det G')
  have t : ∀ (a : ℤ) (A : Matrix (Fin n) (Fin n) ℤ), (a • A).map Int.cast = (a : ℚ) • κ.mapMatrix A := fun a A => Matrix.ext fun _ _ => Int.cast_mul _ _
  have u : ∀ (m : ℕ) a, α ^ m *ᵥ a = a ↔ (G'.map κ) ^ m *ᵥ a = (d : ℚ) ^ m • a := fun m a => by
    rw [h, _root_.smul_pow, smul_mulVec, inv_pow, inv_smul_eq_iff₀ (pow_ne_zero m d2)]
  rw [inv_eq_right_inv i, s]
  refine ⟨i, ⟨((d * G'.det).sign * G'.det) • G', ?_⟩, ⟨((d * G'.det).sign * d * d) • G'.adjugate, ?_⟩, fun k m m0 a => ⟨fun v => ?_, fun v => ?_⟩⟩
  · rw [t, h, smul_smul, Int.cast_mul, show ((G'.det : ℤ) : ℚ) = _ from κ.map_det G']
    congr 1; simp; field_simp
  · rw [t, RingHom.map_adjugate, inv_def, smul_smul, smul_smul, Ring.inverse_eq_inv']
    congr 1; have := d3.ne_zero; push_cast; field_simp
  · have w044465 : (p * p : ZMod (p ^ 2)) = 0 := by rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
    obtain ⟨S, s1, s2⟩ := w221963 hp m m0 G' (d • 1) ((Commute.one_right _).smul_right _)
      (Matrix.ext fun i j => by simp [w269027, ← mul_assoc, w044465, one_apply]) (by rw [map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod (p ^ 2))]; simp [d, ← mul_assoc, w044465])
    have w624511 := congrArg (κ.mapMatrix · *ᵥ a) s2
    simp only [map_mul, map_sub, map_pow, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℚ, _root_.smul_pow, one_pow, ← mulVec_mulVec, sub_mulVec,
      smul_mulVec, one_mulVec, Int.cast_pow] at      w624511
    refine hf z (right_ne_zero_of_mul hw) (fun b     t => (w033666 b).1 (by simpa using (u 1 b).1 (by simpa using k b t))) a ((w033666 a).1 (sub_eq_zero.1
      (eq_zero_of_mulVec_eq_zero (κ.map_det S ▸      Int.cast_ne_zero.2 s1) (w624511.trans (sub_eq_zero.2 ((u m a).1 v))))))
  · clear m0
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, k a v, ih]

end w581521.w380013.w256058

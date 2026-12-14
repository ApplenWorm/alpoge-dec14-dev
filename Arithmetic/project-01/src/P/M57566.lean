import P.M76435
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace w901613.w885523
open MvPolynomial hiding funext
open IntermediateField Matrix w955610
noncomputable section

variable {k ι Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
variable [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {x : ι → Ω} {φ : Ω →ₐ[k] Ω}
theorem Lift.w333840 (l : Lift F x φ) (h : v838904 d F) (D : w927134 k) (E : w927134 Ω)
    (hE : ∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) (hr : ∀ r ∈ v343061 x, E (φ r) = φ (E r)) :
    ∃ u : Matrix ι ι (MvPolynomial ι k), u ∈ w142759 X ∧
      u.map (bind₁ F) = w814908 F (fun i => v811181 D (F i)) + (d : k)⁻¹ • (w874362 F * u * (w874362 F)ᵀ) := by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have inj : Function.Injective (aeval x : MvPolynomial ι k →ₐ[k] Ω) := l.ind
  let ψ := RingEquiv.ofBijective φ (l.v754893 h)
  let M := (aeval x : MvPolynomial ι k →ₐ[k] Ω).mapMatrix (m := ι)
  have mv : ∀ (u : ι → Ω) i, (M (w874362 F) *ᵥ u) i = ∑ a, aeval x (pderiv a (F i)) * u a := fun _ _ => rfl
  have w513829 : IsUnit (M (w874362 F)) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
    obtain ⟨v, v0, w573381⟩ := exists_mulVec_eq_zero_iff.2 z
    obtain ⟨V, hV⟩ := w599980 (aeval (R := k) x).toRingHom (AddMonoidHom.mk' (fun P => ∑ a, aeval x (pderiv a P) * v a)
      fun P Q => by simp only [map_add, add_mul, Finset.sum_add_distrib]) (fun P Q => by
        simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]) fun P e => by
        simp [inj (e.trans (map_zero _).symm)]
    refine v0 (funext fun i => ?_)
    have := v407508 (k := k) (w391106 ψ V) (fun c => (map_eq_zero ψ.symm).2 ((congrArg V (φ.commutes c)).trans (by simpa using hV (C c))))
      (by rintro _ ⟨j, rfl⟩; exact (map_eq_zero ψ.symm).2 ((congrArg V (l.app j)).trans ((hV (F j)).trans (congrFun w573381 j))))
      (l.alg (ψ.symm (x i)))
    have e := (map_eq_zero ψ.symm).1 this
    rw [ψ.apply_symm_apply] at e
    simpa [e, Pi.single_apply, apply_ite (aeval x)] using (hV (X i)).symm)
  have q : ∀ a b : Ω, a ≠ 0 → a * E b - E a * b = a ^ 2 * E (b / a) := fun a b a0 => by
    rw [E.leibniz_div]; simp only [smul_eq_mul]; field_simp
  let L : Matrix ι ι Ω →ₗ[Ω] Matrix ι ι Ω := (d : k)⁻¹ • (LinearMap.mulRight Ω (M (w874362 F))ᵀ).comp (LinearMap.mulLeft Ω (M (w874362 F)))
  have d0 : d ≠ 0 := by have := h.two; omega
  have w325772 : ∀ w, L (M w) = M ((d : k)⁻¹ • (w874362 F * w * (w874362 F)ᵀ)) := fun w => by rw [map_smul, map_mul, map_mul]; rfl
  have hL : ∀ w, L w = (d : k)⁻¹ • (M (w874362 F) * w * (M (w874362 F))ᵀ) := fun _ => rfl
  have hM : ∀ A i j, M A i j = aeval x (A i j) := fun _ _ _ => rfl
  have d1 : (d : k)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 d0)
  have w670450 : Function.Injective L := fun a b e => w513829.mul_right_injective (((isUnit_transpose _).2 w513829).mul_left_injective
    (smul_right_injective _ d1 ((hL a).symm.trans (e.trans (hL b)))))
  have am : ∀ P : MvPolynomial ι k, aeval x P ∈ adjoin k (Set.range x) := fun P =>
    (mem_adjoin_range_iff k x _).2 ⟨P, 1, by rw [map_one, div_one]⟩
  have le : adjoin k (Set.range x) ≤ (adjoin k (Set.range x)).comap φ := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    show φ (x i) ∈ adjoin k (Set.range x)
    rw [l.app]
    exact am _)
  obtain ⟨B, hB⟩ : ∃ B, B = w814908 F fun i => v811181 D (F i) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = w814908 x fun i => E (x i) := ⟨_, rfl⟩
  have hτ : ∀ τ : Ω ≃ₐ[adjoin k (Set.range x)] Ω, ω.map τ ∈ w142759 x ∧ (M B + L ω).map τ = M B + L (ω.map τ) := fun τ => by
    have t1 : ∀ i, τ (x i) = x i := fun i => τ.commutes ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have t2 : ∀ P : MvPolynomial ι k, τ (aeval x P) = aeval x P := fun P => τ.commutes ⟨_, am P⟩
    have w823203 : ∀ (c : k) a, τ (c • a) = c • τ a := fun c a => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, show τ (algebraMap k Ω c) = algebraMap k Ω c from
        (τ.restrictScalars k).commutes c]
    refine ⟨⟨fun i j => ?_, fun i j n => ?_⟩, Matrix.ext fun i j => ?_⟩
    · simp only [hω, Matrix.map_apply, w042358, map_sub, map_mul]; ring
    · simp only [hω, Matrix.map_apply, w042358, map_sub, map_mul, t1]; ring
    · rw [Matrix.map_apply, hL, hL, w536605, w536605]
      simp only [map_add, w823203, map_sum, map_mul, hM, t2, Matrix.map_apply]
  have he : ω.map ψ = M B + L ω := by
    have w012213 : M (w874362 F) *ᵥ x = (d : k) • fun i => aeval x (F i) := funext fun i => by
      rw [mv, Pi.smul_apply, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← (h.hom i).sum_X_mul_pderiv, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_mul, aeval_X, mul_comm]
    have w841755 : M B = w814908 (fun i => aeval x (F i)) fun i => aeval x (v811181 D (F i)) := Matrix.ext fun i j => by
      rw [hM, hB, w042358, w042358, map_sub, map_mul, map_mul]
    rw [hL, w841755, hω, w645443 d0 w012213]
    refine Matrix.ext fun i j => ?_
    have x0 : x i ≠ 0 := l.ind.ne_zero i
    have c1 : ∀ a, ((fun i => aeval x (v811181 D (F i))) + M (w874362 F) *ᵥ fun i => E (x i)) a = E (φ (x a)) := fun a => by
      rw [l.app, v113546 hE]; rfl
    show φ (x i * E (x j) - E (x i) * x j) = _
    rw [w042358, c1, c1, ← l.app i, ← l.app j, q _ _ x0, q _ _ ((map_ne_zero φ).2 x0), map_mul, map_pow,
      ← hr (x j / x i) ⟨j, i, rfl⟩, map_div₀]
  obtain ⟨w, w247127, w187560, w850106⟩ := v588094 l.alg ψ (fun c => ⟨⟨φ c, le c.2⟩, rfl⟩) (M B) ω L w670450 (w142759 x) hτ he
  have : ∀ p : ι × ι, ∃ r s : MvPolynomial ι k, s ≠ 0 ∧ aeval x s * w p.1 p.2 = aeval x r := fun p => by
    obtain ⟨c, hc⟩ := w187560 p.1 p.2
    obtain ⟨r, s, e⟩ := (mem_adjoin_range_iff k x _).1 c.2
    rw [← hc, show algebraMap _ Ω c = _ from e]
    by_cases s0 : s = 0
    · exact ⟨0, 1, one_ne_zero, by simp [s0]⟩
    · exact ⟨r, s, s0, mul_div_cancel₀ _ ((map_ne_zero_iff _ inj).2 s0)⟩
  choose r s s0 hs using this
  obtain ⟨g, a, w586492, ha⟩ : ∃ (g : MvPolynomial ι k) (a : ι × ι → MvPolynomial ι k), g ≠ 0 ∧
      ∀ p, aeval x g * w p.1 p.2 = aeval x (a p) :=
    ⟨∏ p, s p, fun p => (∏ p' ∈ Finset.univ.erase p, s p') * r p, Finset.prod_ne_zero_iff.2 fun p _ => s0 p, fun p => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p), map_mul, map_mul, mul_assoc, hs]⟩
  have w384715 : ∀ t, (∀ p, g ∣ t * a p) → ∃ u, aeval x t • w = M u := fun t ht => by
    choose u hu using ht
    exact ⟨of fun i j => u (i, j), Matrix.ext fun i j => mul_left_cancel₀ ((map_ne_zero_iff _ inj).2 w586492) (by
      rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm, show aeval x g * w i j = _ from ha (i, j), ← map_mul, hu, map_mul]
      rfl)⟩
  obtain ⟨u, hu⟩ := w384715 1 fun p => (h.den g a w586492 (fun t ht p => by
    obtain ⟨u, hu⟩ := w384715 t ht
    obtain ⟨A, hA⟩ : ∃ A, A = (d : k)⁻¹ • (w874362 F * u * (w874362 F)ᵀ) := ⟨_, rfl⟩
    have e1 : aeval x t • w.map ψ = aeval x t • M B + M A := by rw [w850106, smul_add, hA, ← w325772, ← hu, map_smul L]
    have e2 : aeval x t * φ (w p.1 p.2) = aeval x t * aeval x (B p.1 p.2) + aeval x (A p.1 p.2) := congrFun₂ e1 p.1 p.2
    refine ⟨t * B p.1 p.2 + A p.1 p.2, inj ?_⟩
    rw [map_mul, map_mul, ← l.ev, ← l.ev, ← ha p, map_mul, map_add, map_mul, ← e2, mul_left_comm]) p).mul_left 1
  rw [map_one, one_smul] at hu
  rw [hu] at w247127 w850106
  rw [w325772, ← map_add, hB] at w850106
  exact ⟨u, ⟨fun i j => inj (by rw [map_neg]; exact w247127.1 i j), fun i j n => inj (by
    simp only [map_add, map_mul, aeval_X]; exact w247127.2 i j n)⟩,
    Matrix.ext fun i j => inj ((l.ev (u i j)).symm.trans (congrFun₂ w850106 i j))⟩

end
end w901613.w885523

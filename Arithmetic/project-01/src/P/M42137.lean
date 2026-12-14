import P.M48239

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w810138.v028199.v405338

noncomputable section

open Filter Topology Matrix w211692.F w211692.w026710 w810138.v028199.w387038

theorem w761679 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x)
    (hA : ∀ i j, ‖A i j‖ ≤ x) (v : n → ℂ) : ‖A *ᵥ v‖ ≤ Fintype.card n * x * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, x * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hx
    _ = _ := by simp [mul_assoc]

def w335936 {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) : Matrix κ (Fin K) ℂ := Matrix.of fun a j => (A a j : ℂ)

theorem w004690 {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : v957874 A s = w335936 A *ᵥ s := rfl

theorem w902971 {κ : Type} [Fintype κ] {ℓ : ℕ} (G : κ → Fin ℓ → ℤ) (x : ℝ) (hx : 1 ≤ x)
    (hG : ∀ k i, |(G k i : ℝ)| ≤ x) (hinj : ∀ E, v957874 G E = 0 → E = 0) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * x ^ (2 * ℓ + 1) *
      ‖v957874 G E‖ := by
  classical
  let w985113 : Matrix κ (Fin ℓ) ℤ := Matrix.of G
  have w557112 : (w985113ᵀ * w985113).det ≠ 0 := by
    intro h0
    obtain ⟨v, w573381, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (w985113 *ᵥ v) ⬝ᵥ (w985113 *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hz,
        dotProduct_zero]
    have h2 := dotProduct_self_eq_zero.1 h1
    have h3 := hinj (fun i => (v i : ℂ)) (by
      funext k
      have : ∑ j, G k j * v j = 0 := congrFun h2 k
      show ∑ j, (G k j : ℂ) * (v j : ℂ) = 0
      exact_mod_cast this)
    apply w573381
    funext i
    have : (v i : ℂ) = 0 := congrFun h3 i
    exact_mod_cast this
  set H : Matrix (Fin ℓ) (Fin ℓ) ℂ := (w335936 G)ᵀ * w335936 G with hH
  have w830699 : H.det = (((w985113ᵀ * w985113).det : ℤ) : ℂ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [hH, w335936, w985113, Matrix.mul_apply]
  have w110546 : 1 ≤ ‖H.det‖ := by
    rw [w830699, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs w557112
  have w568790 : ∀ k i, ‖w335936 G k i‖ ≤ x := fun k i => by
    simpa [w335936, Complex.norm_intCast] using hG k i
  set y : ℝ := (Fintype.card κ + 1) * x ^ 2 with hy
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hc0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hy1 : 1 ≤ y := by nlinarith
  have w528251 : ∀ i j, ‖H i j‖ ≤ y := by
    intro i j
    calc ‖H i j‖ = ‖∑ k, w335936 G k i * w335936 G k j‖ := by simp [hH, Matrix.mul_apply]
      _ ≤ ∑ k, ‖w335936 G k i * w335936 G k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : κ, x * x := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (w568790 k i) (w568790 k j) (norm_nonneg _) (by linarith)
      _ = Fintype.card κ * x ^ 2 := by simp [sq]
      _ ≤ y := by nlinarith
  have hadj : ∀ i j, ‖H.adjugate i j‖ ≤ ℓ.factorial * y ^ ℓ := by
    intro i j
    rw [Matrix.adjugate_apply]
    have := Matrix.det_le (A := H.updateRow j (Pi.single i 1))
      (abv := NormedField.toAbsoluteValue ℂ) (x := y) (fun a b => by
        show ‖H.updateRow j (Pi.single i 1) a b‖ ≤ y
        rw [Matrix.updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          · simpa using hy1
          · simp only [norm_zero]
            linarith
        · exact w528251 a b)
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have e : H.det • E = H.adjugate *ᵥ ((w335936 G)ᵀ *ᵥ v957874 G E) := by
    rw [w004690, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hH,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have w747348 := w761679 H.adjugate _ (by positivity) hadj ((w335936 G)ᵀ *ᵥ v957874 G E)
  have w583709 := w761679 (w335936 G)ᵀ x (by linarith) (fun i k => w568790 k i) (v957874 G E)
  rw [← e, norm_smul, Fintype.card_fin] at w747348
  calc ‖E‖ ≤ ‖H.det‖ * ‖E‖ := le_mul_of_one_le_left (norm_nonneg _) w110546
    _ ≤ ℓ * (ℓ.factorial * y ^ ℓ) * (Fintype.card κ * x * ‖v957874 G E‖) :=
        w747348.trans (mul_le_mul_of_nonneg_left w583709 (by positivity))
    _ = _ := by rw [hy, mul_pow, ← pow_mul]; ring

theorem w274083 (κ : Type) [Fintype κ] {K ℓ : ℕ} (κ' : Fin K → Fin ℓ → ℚ) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ (A : κ → Fin K → ℤ) (T : ℝ), 1 ≤ T → (∀ k j, |(A k j : ℝ)| ≤ T) →
      (∀ E, v957874 A (v734540 κ' E) = 0 → E = 0) → ∀ E, ‖E‖ ≤ c * T ^ n * ‖v957874 A (v734540 κ' E)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin K × Fin ℓ => κ' p.1 p.2)
  choose k hk using hb
  have w055743 : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hk' : ∀ j i, (k (j, i) : ℂ) = ((b : ℤ) : ℂ) * (κ' j i : ℂ) := by
    intro j i
    have := hk (j, i)
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
    exact_mod_cast this
  set s : ℝ := 1 + ∑ p, |(k p : ℝ)| with hs
  have hs1 : 1 ≤ s := by
    have : 0 ≤ ∑ p, |(k p : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨(ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * s ^ (2 * ℓ + 1) *
    ‖((b : ℤ) : ℂ)‖, 2 * ℓ + 1, by positivity, fun A T hT hA hinj E => ?_⟩
  let G : κ → Fin ℓ → ℤ := fun a i => ∑ j, A a j * k (j, i)
  have hG : ∀ E, v957874 G E = ((b : ℤ) : ℂ) • v957874 A (v734540 κ' E) := by
    intro E
    funext a
    simp only [v957874, G, w876608, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hk',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h := w902971 G (s * T) (one_le_mul_of_one_le_of_one_le hs1 hT) (by
    intro a i
    simp only [G, Int.cast_sum, Int.cast_mul]
    calc |∑ j, (A a j : ℝ) * (k (j, i) : ℝ)| ≤ ∑ j, |(A a j : ℝ) * (k (j, i) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (∑ i', |(k (j, i') : ℝ)|) * T := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (Finset.single_le_sum (f := fun i' => |(k (j, i') : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (hA a j) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ p, |(k p : ℝ)|) * T := by rw [← Finset.sum_mul, Fintype.sum_prod_type]
      _ ≤ s * T := by nlinarith) (fun E hE => hinj E (by
    rw [hG] at hE
    exact (smul_eq_zero.1 hE).resolve_left w055743)) E
  rw [hG, norm_smul, mul_pow] at h
  refine h.trans_eq (by ring)

theorem w689301 {r : ℕ} (e : Fin (r + 1) → ℂ) (he : e ≠ 0) :
    ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)),
      ∀ E, ∃ t : ℂ, t • e = E - ρ (B E) := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ {e})
  rw [finrank_span_singleton he, Module.finrank_fin_fun] at h1
  let φ : ((Fin (r + 1) → ℂ) ⧸ Submodule.span ℂ {e}) ≃ₗ[ℂ] (Fin r → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨ρ, hρ⟩ := (φ.toLinearMap.comp (Submodule.mkQ _)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (φ.surjective.comp (Submodule.mkQ_surjective _)))
  refine ⟨φ.toLinearMap.comp (Submodule.mkQ _), ρ, fun E => Submodule.mem_span_singleton.1 ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  apply φ.injective
  have := LinearMap.congr_fun hρ ((φ.toLinearMap.comp (Submodule.mkQ _)) E)
  rw [map_sub, map_sub, map_zero, sub_eq_zero]
  exact this.symm

theorem w679358 {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B : E →ₗ[ℂ] F) (ρ : F →ₗ[ℂ] E) (b : ℝ) (hb : 0 < b) (x : E) :
    ((b : ℂ) • ρ) (((b : ℂ)⁻¹ • B) x) = ρ (B x) := by
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ this, one_smul]

theorem w217813 {r : ℕ} (w : Fin r → ℂ) (b : ℝ) (hb : 0 < b) (h : ‖w‖ ≤ b) :
    ‖(b : ℂ)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    inv_mul_le_iff₀ hb, mul_one]
  exact h

theorem v986156 {α : Type} (S : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 < 1 + ∑ x ∈ S, f x ∧ ∀ x ∈ S, f x ≤ 1 + ∑ x ∈ S, f x := by
  have h0 : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg fun x _ => hf x
  exact ⟨by linarith, fun x hx => by
    linarith [Finset.single_le_sum (f := f) (fun x _ => hf x) hx]⟩

theorem w656422 {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : v623521 K 0)
    (w765278 : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) : v379283 T S w765278 False := by
  intro s' ℓ μ μ' κ κ' _ _
  have hb := fun m => v986156 (S m) (fun x => ‖v734540 μ' x.1‖) fun _ => norm_nonneg _
  refine ⟨ℓ, fun m => ((1 + ∑ x ∈ S m, ‖v734540 μ' x.1‖ : ℝ) : ℂ)⁻¹ • LinearMap.id,
    fun m => ((1 + ∑ x ∈ S m, ‖v734540 μ' x.1‖ : ℝ) : ℂ) • LinearMap.id, le_rfl,
    Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩,
    Eventually.of_forall fun m d ζ E h => ?_, fun h => h.elim⟩
  · rw [sub_zero]
    exact w217813 _ _ (hb m).1 ((hb m).2 x hx)
  · rw [w679358 _ _ _ (hb m).1]
    simpa using h

theorem w180011 {K : ℕ} {ι L w568087 : Type} [Fintype w568087] (T : ℕ → ℝ) (hT : w211692.GL.w355979 T) (S : v623521 K 0)
    (w765278 : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) (A : ℕ → w568087 → Fin K → ℤ)
    (hA : ∀ᶠ m in w947202, (∀ k j, |(A m k j : ℝ)| ≤ T m) ∧
      (∀ d s ζ, v957874 (A m) s = 0 → v667774 (w765278 m) d ζ → v667774 (w765278 m) d (ζ + s)) ∧
      ∀ x ∈ S m, ‖v957874 (A m) x.1‖ ≤ T m) : v379283 T S w765278 True := by
  classical
  intro s' ℓ μ μ' κ κ' w554030 ⟨C, hC⟩
  rcases (hyperfilter ℕ).em (fun m => ∀ E, v957874 (A m) (v734540 κ' E) = 0 → E = 0) with h | h
  · obtain ⟨c, n, hc, hb⟩ := w274083 w568087 κ'
    have w337249 : ∀ m, 0 < T m ^ (n + 3) := fun m => pow_pos (by linarith [hT.2 m]) _
    set N := ‖LinearMap.toContinuousLinearMap (v734540 κ)‖ with hN
    have w595136 : 0 ≤ N := norm_nonneg _
    refine ⟨ℓ, fun m => ((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • LinearMap.id,
      fun m => ((T m ^ (n + 3) : ℝ) : ℂ) • LinearMap.id, le_rfl, ?_,
      Eventually.of_forall fun m d ζ E h => ?_, fun _ _ => ⟨((n + 3 : ℕ) : ℝ),
        Eventually.of_forall fun m E => ?_⟩⟩
    · filter_upwards [h, hA, hC, hT.1.eventually_ge_atTop (c * (2 + K * (N * (2 * |C|))))]
        with m h1 h2 ⟨c0, h3⟩ h4
      by_cases hn : (S m).Nonempty
      swap
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩
      obtain ⟨x', hx'⟩ := hn
      refine ⟨_, fun x hx => by
        rw [← map_sub _ (v734540 μ' x.1) (v734540 μ' x'.1)]
        refine w217813 _ _ (w337249 m) ?_
        have w857782 := hT.2 m
        have w404670 : 0 ≤ T m := by linarith
        have w277002 := hb (A m) (T m) w857782 h2.1 h1 (v734540 μ' x.1 - v734540 μ' x'.1)
        have e : v957874 (A m) (v734540 κ' (v734540 μ' x.1 - v734540 μ' x'.1)) = v957874 (A m) x.1 - v957874 (A m) x'.1 -
            w335936 (A m) *ᵥ v734540 κ (v734540 μ x.1 - c0 - (v734540 μ x'.1 - c0)) := by
          simp only [w004690, ← Matrix.mulVec_sub]
          congr 1
          have e1 := w554030 x.1
          have e2 := w554030 x'.1
          simp only [map_sub]
          rw [← eq_sub_iff_add_eq'] at e1 e2
          rw [e1, e2]
          abel
        have w747348 : ‖v734540 μ x.1 - c0 - (v734540 μ x'.1 - c0)‖ ≤ 2 * |C| * T m := by
          have := (norm_sub_le _ _).trans (add_le_add (h3 x hx) (h3 x' hx'))
          nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) w404670]
        have w583709 : ‖v734540 κ (v734540 μ x.1 - c0 - (v734540 μ x'.1 - c0))‖ ≤ N * (2 * |C| * T m) :=
          ((LinearMap.toContinuousLinearMap (v734540 κ)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left w747348 w595136)
        have w462446 := (w761679 (w335936 (A m)) (T m) w404670 (fun k j => by
          simpa [w335936, Complex.norm_intCast] using h2.1 k j) _).trans
          (mul_le_mul_of_nonneg_left w583709 (by positivity))
        rw [Fintype.card_fin] at w462446
        have w810668 : ‖v957874 (A m) (v734540 κ' (v734540 μ' x.1 - v734540 μ' x'.1))‖ ≤
            (2 + K * (N * (2 * |C|))) * T m ^ 2 := by
          rw [e]
          have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h2.2.2 x hx) (h2.2.2 x' hx'))) w462446)
          nlinarith
        calc ‖v734540 μ' x.1 - v734540 μ' x'.1‖ ≤ c * T m ^ n * ((2 + K * (N * (2 * |C|))) * T m ^ 2) :=
              w277002.trans (mul_le_mul_of_nonneg_left w810668 (by positivity))
          _ = c * (2 + K * (N * (2 * |C|))) * T m ^ (n + 2) := by ring
          _ ≤ T m * T m ^ (n + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = T m ^ (n + 3) := by ring⟩
    · rw [w679358 _ _ _ (w337249 m)]
      simpa using h
    · rw [Real.rpow_natCast]
      show ‖E‖ ≤ _ * ‖((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • E‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (w337249 m),
        mul_inv_cancel_left₀ (w337249 m).ne']
  · obtain _ | r := ℓ
    · obtain ⟨m, hm⟩ := h.exists
      exact absurd (fun E _ => Subsingleton.elim _ _) hm
    have key : ∀ m, ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ))
        (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)), (¬ ∀ E, v957874 (A m) (v734540 κ' E) = 0 → E = 0) →
        ∀ E, v957874 (A m) (v734540 κ' (E - ρ (B E))) = 0 := by
      intro m
      by_cases hm : ∀ E, v957874 (A m) (v734540 κ' E) = 0 → E = 0
      · exact ⟨0, 0, fun h => absurd hm h⟩
      obtain ⟨e, he⟩ := not_forall.1 hm
      obtain ⟨he1, w441559⟩ := Classical.not_imp.1 he
      obtain ⟨B, ρ, hB⟩ := w689301 e w441559
      refine ⟨B, ρ, fun _ E => ?_⟩
      obtain ⟨t, ht⟩ := hB E
      rw [← ht, map_smul, w004690, Matrix.mulVec_smul, ← w004690, he1, smul_zero]
    choose B ρ hB using key
    have hb := fun m => v986156 (S m) (fun x => ‖B m (v734540 μ' x.1)‖) fun _ => norm_nonneg _
    refine ⟨r, fun m => ((1 + ∑ x ∈ S m, ‖B m (v734540 μ' x.1)‖ : ℝ) : ℂ)⁻¹ • B m,
      fun m => ((1 + ∑ x ∈ S m, ‖B m (v734540 μ' x.1)‖ : ℝ) : ℂ) • ρ m, Nat.le_succ r,
      Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩, ?_, fun _ h => absurd h (by omega)⟩
    · rw [sub_zero]
      exact w217813 _ _ (hb m).1 ((hb m).2 x hx)
    · filter_upwards [h, hA] with m h1 h2 d ζ E h3
      rw [w679358 _ _ _ (hb m).1]
      exact h2.2.1 _ _ _ (hB m h1 E) h3

theorem w348235 : w211692.w026710.w370804 :=
  w801354 w211692.GL.w875832.w779200 w371656.w185772 w371656.w954991 w371656.w245799
    w125321.w265102 w125321.w542957 w125321.w455643 w371656.w080237
    w371656.w738067 w125321.w284948 w125321.w890549

section
variable {K : ℕ} {ι L α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  (F : α → (Fin K → ℂ) → ℂ) (w421579 : ℕ → Finset (Fin K → ℂ)) (v : ℕ → (Fin K → ℂ) → ι → ℤ)
  (a : ℕ → β → α → ℂ) (R : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)

abbrev w064955 : v827334 where
  K := K
  ι := ι
  L := L
  w287700 m d ζ := w273579 F (a m) ζ ∧ v667774 (R m) d ζ
  w161820 m d ζ := ζ ∈ w421579 m ∧ (∃ p' ∈ w421579 m, d = v m p') ∧ v667774 (R m) (w519884 d) ζ
  R l m ζ := MvPolynomial.bind₁ (Sum.elim MvPolynomial.X fun j => MvPolynomial.C (ζ j)) (R m l)

def w197751 (d : ℕ → ι → ℤ) (m : ℕ) (l : L) : MvPolynomial (Empty ⊕ Fin K) ℂ :=
  MvPolynomial.bind₁ (Sum.elim (fun e => MvPolynomial.C (w519884 (d m) e))
    fun j => MvPolynomial.X (Sum.inr j)) (R m l)

abbrev v132643 (d : ℕ → ι → ℤ) : v827334 where
  K := K
  ι := Empty
  L := Empty
  w287700 m d' ζ := w273579 F (a m) ζ ∧ v667774 (w197751 R d m) d' ζ
  w161820 m _ ζ := (w064955 F w421579 v a R).w161820 m (d m) ζ
  R l _ _ := l.elim

omit [Fintype ι] [DecidableEq ι] in
theorem w369674 (d : ℕ → ι → ℤ) (m : ℕ) (d' : Empty → ℂ) (ζ : Fin K → ℂ) :
    v667774 (w197751 R d m) d' ζ ↔ v667774 (R m) (w519884 (d m)) ζ := by
  refine forall_congr' fun l => ?_
  rw [w197751, w371656.w384501]
  have : (fun i => MvPolynomial.eval (Sum.elim d' ζ) (Sum.elim (fun e => MvPolynomial.C (w519884 (d m) e))
      (fun j => MvPolynomial.X (Sum.inr j)) i)) = Sum.elim (w519884 (d m)) ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem w955926 (m : ℕ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    (∀ l, MvPolynomial.eval d ((w064955 F w421579 v a R).R l m ζ) = 0) ↔ v667774 (R m) d ζ := by
  refine forall_congr' fun l => ?_
  show MvPolynomial.eval d (MvPolynomial.bind₁ _ (R m l)) = 0 ↔ _
  rw [w371656.w384501]
  have : (fun i => MvPolynomial.eval d (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (ζ j)) i)) =
      Sum.elim d ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem v537254 [Fintype L] [Fintype β] (κ : Type) [Fintype κ] (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (δ : ℕ)
    (w846735 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (w745872 '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q) (T : ℕ → ℝ) (hT : w211692.GL.w355979 T)
    (w795580 : ∀ m l, (R m l).totalDegree ≤ δ)
    (w167635 : ∀ m, ∀ p ∈ w421579 m, p ∈ 𝔉 ∧ w273579 F (a m) p ∧ ∀ e, |(v m p e : ℝ)| ≤ T m)
    (hA : ∀ m, ∀ p' ∈ w421579 m, ∃ A : κ → Fin K → ℤ, (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
      (∀ s ζ, v957874 A s = 0 → v667774 (R m) (w519884 (v m p')) ζ → v667774 (R m) (w519884 (v m p')) (ζ + s)) ∧
      ∀ p ∈ w421579 m, v667774 (R m) (w519884 (v m p')) p → ‖v957874 A p‖ ≤ T m)
    (S : v623521 K 0) (g : w282877 (w064955 F w421579 v a R)) (hR : D.w167928 (w064955 F w421579 v a R) S g) (hB : w524132 T S) :
    False := by
  classical
  refine D.v467982 (w064955 F w421579 v a R) T ⟨fun m d ζ h => (w955926 F w421579 v a R m d ζ).2 h.2,
    fun m d d' ζ ζ' h h' hr => ⟨h.1, h'.2.1, (w955926 F w421579 v a R m _ ζ).1 hr⟩⟩ ?_ ?_ S g hT hR hB
  · intro S g _ hR hB hM Pm δ' hd hP
    obtain ⟨S', w196953, h1, h2, h3, -⟩ := w765612 (w064955 F w421579 v a R) T S g hT hB hM F a 𝔉 c R δ w846735 hF
      w795580 (fun _ _ _ => Iff.rfl) (w251443 hR fun m x h => by
        obtain ⟨⟨h1, ⟨p', hp', h2⟩, h3⟩, -⟩ := h
        refine ⟨(w167635 m _ h1).1, ⟨(w167635 m _ h1).2.1, h3⟩, ?_⟩
        rw [h2]
        exact (w167635 m _ hp').2.2) False (w656422 T S R) Pm δ' hd hP
    exact ⟨S', w196953, h1, h2, h3⟩
  · intro S g hR hB hC
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ι → ℤ, ∀ᶠ m in w947202, ∀ x ∈ S m, g m x = d m := Filter.Eventually.choice hC
    have key : ∀ m, ∃ A : κ → Fin K → ℤ, (∃ p' ∈ w421579 m, d m = v m p') →
        (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
        (∀ s ζ, v957874 A s = 0 → v667774 (R m) (w519884 (d m)) ζ → v667774 (R m) (w519884 (d m)) (ζ + s)) ∧
        ∀ p ∈ w421579 m, v667774 (R m) (w519884 (d m)) p → ‖v957874 A p‖ ≤ T m := by
      intro m
      by_cases h : ∃ p' ∈ w421579 m, d m = v m p'
      · obtain ⟨p', hp', e⟩ := h
        obtain ⟨A, hA'⟩ := hA m p' hp'
        exact ⟨A, fun _ => e ▸ hA'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose A hA' using key
    refine w348235 (v132643 F w421579 v a R d) T ⟨fun l => l.elim, fun _ _ _ _ l => l.elim,
      fun _ _ _ _ _ h _ _ => h⟩ w211692.v527048.w526903 w211692.B.v232118.w419360
      w211692.F.w921727.w207411 w211692.F.w921727.w872669 ?_ S (fun _ _ e => e.elim) hT ?_ hB
    · intro S g _ hR hB hM Pm δ' hd hP
      obtain ⟨S', w196953, h1, h2, h3, h4⟩ := w765612 (v132643 F w421579 v a R d) T S g hT hB hM F a 𝔉 c
        (w197751 R d) δ w846735 hF (fun m l => (w371656.w028734 _ (by
          rintro (e | j)
          · simp
          · simp) _).trans (w795580 m l)) (fun _ _ _ => Iff.rfl) (w251443 hR fun m x h =>
          ⟨(w167635 m _ h.1.1).1, ⟨(w167635 m _ h.1.1).2.1, (w369674 R d m _ _).2 h.1.2.2⟩,
            fun e => e.elim⟩) True (w180011 T hT S _ A (by
          filter_upwards [hR, w125321.w218367 hT hB] with m h1 ⟨x, hx⟩
          obtain ⟨a1, a2, a3⟩ := hA' m (h1 x hx).1.2.1
          refine ⟨a1, fun d' s ζ hs h => (w369674 R d m _ _).2 (a2 s ζ hs ((w369674 R d m _ _).1 h)),
            fun y hy => a3 _ (h1 y hy).1.1 (h1 y hy).1.2.2⟩)) Pm δ' hd hP
      exact ⟨S', w196953, h1, h2, h3.inj, h3.base, h3.w261823, h3.w206765, h3.w674636, h3.w281465,
        h3.w782393, h3.w298176, h3.w254282, h3.w232487, h3.w689330, h3.w888895, h3.w826657, h3.w834649,
        h3.w482009, h4 trivial, h3.encode, h3.w199536⟩
    · filter_upwards [hR, hd] with m h1 h2 x hx
      have h3 : (w064955 F w421579 v a R).w161820 m (d m) x.1 := h2 x hx ▸ (h1 x hx).1
      refine ⟨h3, fun ⟨d', ζ, _, w583709, w462446, w810668, w623347, _⟩ => (h1 x hx).2 ⟨d m, h3, fun _ => w519884 (d m), ζ,
        analyticAt_const, w583709, w462446, rfl, w810668,
        w623347.mono fun s hs => ⟨hs.1, (w369674 R d m _ _).1 hs.2⟩, fun e e' => ?_⟩⟩
      refine ⟨MvPolynomial.X 0 - MvPolynomial.C (w519884 (d m) e), ?_, Eventually.of_forall fun s => by simp⟩
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ => w519884 (d m) e + 1)) h0
      simp at h1

end

end

end w810138.v028199.v405338

namespace w810138.v028199

open Filter Topology w211692.F w211692.w026710

theorem w733132 : w239087 := by
  intro K δ ι L κ α β _ _ _ _ _ F 𝔉 c w846735 hF ε hε
  classical
  by_contra w713276
  have key := fun m : ℕ => not_exists.1 w713276 (m : ℝ)
  simp only [not_forall, exists_prop] at key
  choose T w421579 v a R w857782 w795580 w167635 hA hc hno using key
  let T' : ℕ → ℝ := fun m => max (T m) m
  have hle : ∀ m, T m ≤ T' m := fun m => le_max_left _ _
  let S : v623521 K 0 := fun m => (w421579 m).image (fun z => (z, (0 : Fin 0 → ℂ)))
  refine v405338.v537254 F w421579 v a R κ 𝔉 c δ w846735 hF T' ?_ w795580
    (fun m p hp => ⟨(w167635 m p hp).1, (w167635 m p hp).2.1, fun e => ((w167635 m p hp).2.2.2 e).trans (hle m)⟩)
    (fun m p' hp' => ?_) S (fun m x => v m x.1) ?_ ?_
  · refine ⟨?_, fun m => le_trans (w857782 m) (hle m)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) w947202 atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · obtain ⟨A, h1, h2, h3⟩ := hA m p' hp'
    exact ⟨A, fun k j => (h1 k j).trans (hle m), h2, fun p hp h => (h3 p hp h).trans (hle m)⟩
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨hz, ⟨z, hz, rfl⟩, (w167635 m z hz).2.2.1⟩, ?_⟩
    rintro ⟨d₀, ⟨-, ⟨p', hp', rfl⟩, -⟩, hG⟩
    exact hno m ⟨z, hz, p', hp', hG⟩
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [w148827.w829098] with m hm
    have hcard : (S m).card = (w421579 m).card :=
      Finset.card_image_of_injective _ (fun z w hzw => congrArg Prod.fst hzw)
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have w706548 : 1 ≤ T m ^ ε := Real.one_le_rpow (w857782 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) w706548
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (w857782 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

end w810138.v028199

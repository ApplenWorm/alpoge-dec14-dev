module
public import P.M04658
public import P.M12460

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p}
  {m : w892617 p → Fin r → Fin r → w012249 p} {R : w892617 p → ℍ → ℍ → ℂ}

private theorem w871312 {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U) {e : ℕ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (he : (e : ℕ∞) ≤ analyticOrderAt f a) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z, f z = (z - a) ^ e * g z := by
  classical
  obtain ⟨g₀, hg₀, hfg⟩ := (natCast_le_analyticOrderAt (hf.analyticAt (hU.mem_nhds ha))).mp he
  refine ⟨fun z => if z = a then g₀ a else f z / (z - a) ^ e, fun z hz => ?_, fun z => ?_⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hza : z = a
    · subst hza
      refine hg₀.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [hfg] with w hw
      split_ifs with h
      · rw [h]
      · rw [hw, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero e (sub_ne_zero.mpr h))]
    · have hd : DifferentiableAt ℂ (fun w => f w / (w - a) ^ e) z :=
        (hf.differentiableAt (hU.mem_nhds hz)).div (by fun_prop)
          (pow_ne_zero e (sub_ne_zero.mpr hza))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hza] with w hw
      simp only [hw, ↓reduceIte]
  · dsimp only
    split_ifs with h
    · rw [h]; exact hfg.self_of_nhds
    · rw [mul_div_cancel₀ _ (pow_ne_zero e (sub_ne_zero.mpr h))]

open Classical in
private theorem w503265 {κ : Type*} (s : Finset κ) (g : κ → ℂ) (e : κ → ℕ) {U : Set ℂ}
    (hU : IsOpen U) {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (w623420 : Metric.closedBall z₀ ρ ⊆ U)
    (hg : ∀ k ∈ s, dist (g k) z₀ ≤ ρ / 2) {f : ℂ → ℂ} {K : ℝ} (hf : DifferentiableOn ℂ f U)
    (hK : ∀ z ∈ Metric.sphere z₀ ρ, ‖f z‖ ≤ K)
    (ho : ∀ k ∈ s, ((∑ j ∈ s with g j = g k, e j : ℕ) : ℕ∞) ≤ analyticOrderAt f (g k))
    {z : ℂ} (hz : z ∈ Metric.closedBall z₀ ρ) :
    ‖f z‖ ≤ K * ∏ k ∈ s, (‖z - g k‖ / (ρ / 2)) ^ e k := by
  have hmem : ∀ k ∈ s, g k ∈ U := fun k hk =>
    w623420 (Metric.mem_closedBall.mpr (by linarith [hg k hk]))
  induction s using Finset.induction_on generalizing f K with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (hf.diffContOnCl_ball w623420) (by rwa [frontier_ball _ hρ.ne']) (by rwa [closure_ball _ hρ.ne'])
  | insert a s ha ih =>
    have w994966 := Finset.mem_insert_self a s
    obtain ⟨h, hh, hfh⟩ := w871312 hU (hmem a w994966) hf (e := e a) (le_trans
      (Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter (p := fun j => g j = g a).mpr ⟨w994966, rfl⟩))) (ho a w994966))
    have hK' : ∀ w ∈ Metric.sphere z₀ ρ, ‖h w‖ ≤ K / (ρ / 2) ^ e a := fun w hw => by
      have h1 : ρ / 2 ≤ ‖w - g a‖ := by
        have := dist_triangle w (g a) z₀
        rw [Metric.mem_sphere.mp hw, dist_eq_norm w] at this
        linarith [hg a w994966]
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine le_trans ?_ (hK w hw)
      rw [hfh, norm_mul, norm_pow]
      gcongr
    have ho' : ∀ k ∈ s, ((∑ j ∈ s with g j = g k, e j : ℕ) : ℕ∞) ≤ analyticOrderAt h (g k) := by
      intro k hk
      have hk' := Finset.mem_insert_of_mem (b := a) hk
      have h1 := ho k hk'
      have w759487 : AnalyticAt ℂ (fun w => w - g a) (g k) := by fun_prop
      rw [show f = (fun w => w - g a) ^ e a * h from funext hfh, analyticOrderAt_mul (w759487.pow _)
        (hh.analyticAt (hU.mem_nhds (hmem k hk'))), analyticOrderAt_pow w759487,
        Finset.filter_insert] at h1
      split_ifs at h1 with hak
      · rw [Finset.sum_insert (fun h => ha (Finset.mem_of_mem_filter _ h)), ← hak,
          analyticOrderAt_id_sub_const_self, Nat.cast_add, nsmul_one] at h1
        rw [← hak]
        exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).mp h1
      · rwa [analyticOrderAt_id_sub_const_of_ne (Ne.symm hak), nsmul_zero, zero_add] at h1
    have := ih (fun k hk => hg k (Finset.mem_insert_of_mem hk)) hh hK' ho'
      fun k hk => hmem k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert ha, hfh, norm_mul, norm_pow, div_pow]
    calc _ ≤ ‖z - g a‖ ^ e a * (K / (ρ / 2) ^ e a * ∏ k ∈ s, (‖z - g k‖ / (ρ / 2)) ^ e k) := by
          gcongr
      _ = _ := by ring

open Classical in
private theorem w575177 {ι κ : Type*} {l : Filter ι} [l.NeBot] (s : Finset κ)
    (g : κ → ι → ℂ) (e : κ → ℕ) {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {f : ι → ℂ → ℂ} {f₀ : ℂ → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hf₀ : AnalyticAt ℂ f₀ z₀) (hlim : ∀ z ∈ U, Tendsto (fun i => f i z) l (𝓝 (f₀ z))) {K : ℝ}
    (hK : ∀ᶠ x in l ×ˢ 𝓝 z₀, ‖f x.1 x.2‖ ≤ K) (hg : ∀ k ∈ s, Tendsto (g k) l (𝓝 z₀))
    (ho : ∀ᶠ i in l, ∀ k ∈ s,
      ((∑ j ∈ s with g j i = g k i, e j : ℕ) : ℕ∞) ≤ analyticOrderAt (f i) (g k i)) :
    ((∑ k ∈ s, e k : ℕ) : ℕ∞) ≤ analyticOrderAt f₀ z₀ := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp hK
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hQ.and (hU.mem_nhds hz₀))
  have hg' : ∀ᶠ i in l, ∀ k ∈ s, dist (g k i) z₀ ≤ ρ / 2 :=
    (eventually_all_finset s).mpr fun k hk => hg k hk (Metric.closedBall_mem_nhds z₀ (half_pos hρ))
  refine w674159 hf₀ (IsBigO.of_bound (K / (ρ / 2) ^ ∑ k ∈ s, e k) ?_)
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z₀ hρ)] with z hz
  have w602443 : Tendsto (fun i => K * ∏ k ∈ s, (‖z - g k i‖ / (ρ / 2)) ^ e k) l
      (𝓝 (K * ∏ k ∈ s, (‖z - z₀‖ / (ρ / 2)) ^ e k)) :=
    (tendsto_finsetProd s fun k hk =>
      (((hg k hk).const_sub z).norm.div_const _).pow _).const_mul K
  refine (le_of_tendsto_of_tendsto (hlim z (hball hz).2).norm w602443 ?_).trans_eq ?_
  · filter_upwards [hP, hg', ho] with i hi hgi w642795
    exact w503265 s (g · i) e hU hρ (fun w hw => (hball hw).2) hgi (hf i)
      (fun w hw => hPQ hi (hball (Metric.sphere_subset_closedBall hw)).1) w642795 hz
  · rw [Finset.prod_pow_eq_pow_sum, div_pow, norm_pow]
    ring

private theorem w300458 (h : w699184 c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t) {M : ℕ}
    {u v Y : ℝ} (hu : 0 < u) (hY : ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → (τ₂ : ℂ) = u * τ₁ + v →
      (M : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂)
    {τ₁ τ₂ : ℍ} (hτ : (τ₂ : ℂ) = u * τ₁ + v) :
    (M : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  simp only [fun τ₁ (τ₂ : ℍ) => natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := M)
    (h.w623620 hψ τ₁ _ τ₂.im_pos)] at hY ⊢
  intro k hk
  set Φ : ℂ → ℂ := fun w => ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i (ofComplex w)) *
    iteratedDeriv k (fun z => b i' (ofComplex z)) (u * w + v) with hΦ
  have hD : ∀ τ₁ τ₂ : ℍ, (τ₂ : ℂ) = u * τ₁ + v →
      iteratedDeriv k (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ = Φ τ₁ := fun τ₁ τ₂ hτ => by
    simp only [h.w150139 hψ, hΦ, ← hτ, ofComplex_apply]
    rw [iteratedDeriv_fun_sum fun i _ =>
      (analyticAt_const.fun_mul (h.w796720 i _ τ₂.im_pos)).contDiffAt]
    simp only [iteratedDeriv_const_mul_field]
  have w588651 : ∀ w : ℂ, 0 < w.im → 0 < ((u : ℂ) * w + v).im := fun w hw => by
    simpa using mul_pos hu hw
  have hA : AnalyticOnNhd ℂ Φ {z | 0 < z.im} := fun w hw => by
    have hL : AnalyticAt ℂ (fun w : ℂ => (u : ℂ) * w + v) w := by fun_prop
    simp only [hΦ, iteratedDeriv_eq_iterate]
    exact Finset.analyticAt_fun_sum _ fun i' _ => (Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (h.w796720 i w hw)).mul
        (((h.w796720 i').iterated_deriv k _ (w588651 w hw)).comp_of_eq hL rfl)
  have w597482 : max Y 0 < (((max Y 0 + 1 : ℝ) : ℂ) * Complex.I).im := by simp
  have w000881 : Φ =ᶠ[𝓝 (((max Y 0 + 1 : ℝ) : ℂ) * Complex.I)] 0 := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds w597482)] with w hw
    have hw0 : 0 < w.im := (le_max_right _ _).trans_lt hw
    exact (hD ⟨w, hw0⟩ ⟨_, w588651 w hw0⟩ rfl).symm.trans
      (hY ⟨w, hw0⟩ ⟨_, w588651 w hw0⟩ ((le_max_left _ _).trans_lt hw) rfl k hk)
  exact (hD τ₁ τ₂ hτ).trans (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected ((le_max_right _ _).trans_lt w597482) w000881 τ₁.im_pos)

private theorem w360198 (h : w699184 c m₀ N₀ t A r b β n m R)
    (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t) {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h₀ : X₀ 1 0 = 0) {D : ℤ} (hD : D ≠ 0)
    (hs : ∀ X ∈ s, 0 < X.det ∧ 0 < X 0 0 ∧ ∃ k : ℤ, D • X = k • X₀) {τ₁ τ₂ : ℍ}
    (hτ : w891620 X₀ τ₁ τ₂) : ((∑ X ∈ s, (24 * w335448 c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨w557112, hτ⟩ := hτ
  rw [Matrix.det_fin_two, h₀, mul_zero, sub_zero] at w557112
  have hd : (X₀ 1 1 : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul w557112.ne'
  have hu : (0 : ℝ) < X₀ 0 0 / X₀ 1 1 := div_pos_iff.mpr (by exact_mod_cast mul_pos_iff.mp w557112)
  obtain ⟨Y, hY⟩ := h.w881962 H hψ
  refine w300458 h hψ (v := X₀ 0 1 / X₀ 1 1) (Y := max Y (Y / (X₀ 0 0 / X₀ 1 1))) hu
    (fun σ₁ σ₂ h₁ hσ => hY σ₁ σ₂ ((le_max_left _ _).trans_lt h₁) ?_ s fun X hX => ?_) ?_
  · have := (div_lt_iff₀' hu).mp ((le_max_right _ _).trans_lt h₁)
    rw [← coe_im σ₂, hσ]
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul, coe_im]
  · obtain ⟨h1, h2, k, hk⟩ := hs X hX
    have e := fun i j => congrFun (congrFun hk i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at e
    have w754179 : X 1 0 = 0 := by simpa [h₀, hD] using e 1 0
    refine ⟨⟨h1, mul_left_cancel₀ (Int.cast_ne_zero (α := ℂ).mpr hD) ?_⟩, w754179, h2⟩
    have e' := fun i j => congrArg (Int.cast : ℤ → ℂ) (e i j)
    push_cast at e' hσ
    field_simp at hσ
    rw [w754179, Int.cast_zero]
    linear_combination σ₁ * e' 0 0 + e' 0 1 - σ₂ * e' 1 1 - k * hσ
  · rw [h₀] at hτ
    push_cast at hτ ⊢
    field_simp
    linear_combination -hτ

private theorem w049613 (hF : w286646) (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) {X Z : Matrix (Fin 2) (Fin 2) ℤ} (w512847 : Z = g.1 * X ∨ Z = -(g.1 * X)) :
    w335448 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) Z = w335448 c ψ X := by
  classical
  have hneg : ∀ X, w335448 c ψ (-X) = w335448 c ψ X := fun X => by
    unfold w335448
    refine if_congr ⟨?_, ?_⟩ rfl ?_
    · rintro ⟨k, u, h⟩
      exact ⟨-k, u, by rw [mul_neg, _root_.neg_smul, ← h, neg_neg]⟩
    · rintro ⟨k, u, h⟩
      exact ⟨-k, u, by rw [mul_neg, _root_.neg_smul, ← h]⟩
    · rw [Matrix.map_neg _ Int.cast_neg, H.v872794 hF hψ, Matrix.det_neg]
      simp
  have hmul : ∀ X, w335448 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g.1 * X) =
      w335448 c ψ X := fun X => by
    unfold w335448
    refine if_congr ⟨?_, ?_⟩ rfl ?_
    · rintro ⟨k, u, h⟩
      refine ⟨k, g⁻¹ * u, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_smul, ← h, ← Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mul]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, g * u, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_smul]⟩
    · have := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
        (-X.det) (X.map (↑))
      rw [Matrix.det_mul, g.2, one_mul, ← this,
        show (g.1 * X).map ((↑) : ℤ → ZMod p) = _ from Matrix.map_mul (f := Int.castRingHom _)]
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      rfl
  rcases w512847 with rfl | rfl
  · exact hmul X
  · rw [← Matrix.mul_neg, hmul, hneg]

private theorem w194664 (hF : w286646) (h : w699184 c m₀ N₀ t A r b β n m R)
    (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t) {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hs : ∀ X ∈ s, 0 < X.det ∧ -X ∉ s ∧ ∃ k : ℤ, X₀.det • X = k • X₀) {τ₁ τ₂ : ℍ}
    (hτ : w891620 X₀ τ₁ τ₂) : ((∑ X ∈ s, (24 * w335448 c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), (g.1 * X₀) 1 0 = 0 := by
    obtain ⟨a, d, ha, hd, hu⟩ := extract_gcd (X₀ 0 0) (X₀ 1 0)
    obtain ⟨u, v, huv⟩ := (gcd_isUnit_iff a d).mp hu
    refine ⟨⟨!![u, v; -d, a], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩, ?_⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination a * hd - d * ha
  have w387345 : ∀ τ : ℍ, ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1) := fun τ => by
    rw [coe_specialLinearGroup_apply]
    simp
  have hden : (g 1 0 : ℂ) * τ₂ + g 1 1 ≠ 0 := fun h0 => (g • τ₂).ne_zero (by rw [w387345, h0, div_zero])
  have w557112 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, (g.1 * X).det = X.det := fun X => by
    rw [Matrix.det_mul, g.2, one_mul]
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
    rw [Matrix.det_mul, hψ, show (g.1.map ((↑) : ℤ → ZMod p)).det = _ from
      ((Int.castRingHom (ZMod p)).map_det g.1).symm, g.2, map_one, one_mul]
  set ν : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun X =>
    if 0 < (g.1 * X) 0 0 then g.1 * X else -(g.1 * X) with hν
  have w103719 : ∀ X, ν X = g.1 * X ∨ ν X = -(g.1 * X) := fun X => ite_eq_or_eq _ _ _
  have hinj : Set.InjOn ν s := fun X hX X' hX' w477127 => by
    have hc : ∀ {X X'}, g.1 * X = g.1 * X' → X = X' := fun {X X'} h => by
      simpa [← Matrix.mul_assoc, Matrix.adjugate_mul] using congrArg ((g⁻¹).1 * ·) h
    rcases w103719 X with h1 | h1 <;> rcases w103719 X' with h2 | h2 <;> rw [h1, h2] at w477127
    · exact hc w477127
    · exact absurd (hc (w477127.trans (Matrix.mul_neg _ _).symm) ▸ hX) (hs X' hX').2.1
    · exact absurd (hc (w477127.symm.trans (Matrix.mul_neg _ _).symm) ▸ hX') (hs X hX).2.1
    · exact hc (neg_injective w477127)
  have key := w360198 h H hψ' (s := s.image ν) hg hτ.1.ne' (τ₁ := τ₁) (τ₂ := g • τ₂)
    (fun Z w512847 => ?_) ⟨w557112 X₀ ▸ hτ.1, ?_⟩
  · rw [Finset.sum_image hinj] at key
    simp only [fun X => w049613 hF H hψ g (w103719 X)] at key
    set μ : ℂ → ℂ := fun z => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)
    have hμ : AnalyticAt ℂ μ τ₂ := AnalyticAt.div (by fun_prop) (by fun_prop) hden
    have w000881 : (fun z : ℂ => R ψ τ₁ (ofComplex z)) =ᶠ[𝓝 (τ₂ : ℂ)]
        (fun z : ℂ => R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (ofComplex z)) ∘ μ := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos] with z hz
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hz, show μ z = _ from (w387345 ⟨z, hz⟩).symm,
        ofComplex_apply, (h.w635701 ψ 1 g τ₁ _ hψ).1]
    have hA := h.w623620 hψ' τ₁ _ (g • τ₂).im_pos
    rw [w387345] at key hA
    rw [analyticOrderAt_congr w000881, AnalyticAt.analyticOrderAt_comp (g := μ) hA hμ]
    exact key.trans (le_mul_of_one_le_right' (Order.one_le_iff_ne_zero.mpr
      ((hμ.sub analyticAt_const).analyticOrderAt_ne_zero.mpr (sub_self _))))
  · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp w512847
    obtain ⟨h1, -, k, hk⟩ := hs X hX
    have hk' : X₀.det • (g.1 * X) = k • (g.1 * X₀) := by
      rw [← Matrix.mul_smul, hk, Matrix.mul_smul]
    have w754179 : (g.1 * X) 1 0 = 0 := by
      simpa [hg, hτ.1.ne'] using congrFun (congrFun hk' 1) 0
    have w783849 : (g.1 * X) 0 0 ≠ 0 := fun h0 => by
      rw [← w557112, Matrix.det_fin_two, h0, w754179] at h1
      simp at h1
    simp only [hν]
    split_ifs with h0
    · exact ⟨w557112 X ▸ h1, h0, k, hk'⟩
    · refine ⟨by rw [Matrix.det_neg, w557112]; simpa, ?_, -k, by rw [smul_neg, _root_.neg_smul, hk']⟩
      rw [Matrix.neg_apply]
      omega
  · rw [w387345]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℂ) * hτ.2

private theorem w676280 {X X₀ : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ σ₁ σ₂ : ℍ}
    (h : w891620 X τ₁ τ₂) (h₀ : w891620 X₀ τ₁ τ₂) (k : w891620 X σ₁ σ₂) (k₀ : w891620 X₀ σ₁ σ₂)
    (w713276 : (σ₁ : ℂ) ≠ τ₁) : ∃ k : ℤ, X₀.det • X = k • X₀ := by
  obtain ⟨A, hA⟩ : ∃ A, A = X 0 0 * X₀ 1 0 - X₀ 0 0 * X 1 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = X 0 0 * X₀ 1 1 + X 0 1 * X₀ 1 0 - X₀ 0 0 * X 1 1 - X₀ 0 1 * X 1 0 :=
    ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = X 0 1 * X₀ 1 1 - X₀ 0 1 * X 1 1 := ⟨_, rfl⟩
  have hQ : ∀ {τ₁ τ₂ : ℍ}, w891620 X τ₁ τ₂ → w891620 X₀ τ₁ τ₂ →
      (A : ℂ) * τ₁ ^ 2 + B * τ₁ + C = 0 := fun {τ₁ τ₂} h h₀ => by
    rw [hA, hB, hC]
    push_cast
    linear_combination (X₀ 1 0 * τ₁ + X₀ 1 1 : ℂ) * h.2 - (X 1 0 * τ₁ + X 1 1 : ℂ) * h₀.2
  have h1 : (A : ℂ) * (σ₁ + τ₁) + B = 0 := mul_left_cancel₀ (sub_ne_zero.mpr w713276) (by
    linear_combination hQ k k₀ - hQ h h₀)
  have w671926 : A = 0 := by
    simpa [(add_pos σ₁.im_pos τ₁.im_pos).ne'] using congrArg Complex.im h1
  have hB0 : B = 0 := by simpa [w671926] using h1
  have w819175 : C = 0 := by simpa [w671926, hB0] using hQ h h₀
  rw [w671926] at hA
  rw [hB0] at hB
  rw [w819175] at hC
  refine ⟨X₀ 1 1 * X 0 0 - X₀ 0 1 * X 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two,
    Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination X₀ 0 1 * hA
  · linear_combination X₀ 0 1 * hB - X₀ 0 0 * hC
  · linear_combination X₀ 1 1 * hA
  · linear_combination X₀ 1 1 * hB - X₀ 1 0 * hC

theorem w699184.w491430 (hF : w286646)
    (h : w699184 c m₀ N₀ t A r b β n m R) (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, w891620 X τ₁ τ₂ ∧ -X ∉ s) :
    (((24 * ∑ X ∈ s, w335448 c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) (τ₂ : ℂ) := by
  classical
  have hle : (24 * ∑ X ∈ s, w335448 c ψ X).toNat ≤
      ∑ X ∈ s, (24 * w335448 c ψ X).toNat := by
    rw [Int.toNat_le, Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun X _ => Int.self_le_toNat _
  refine (Nat.cast_le.mpr hle).trans ?_
  set g : Matrix (Fin 2) (Fin 2) ℤ → ℂ → ℂ := fun X w => (X 0 0 * w + X 0 1) / (X 1 0 * w + X 1 1)
  have hden : ∀ X ∈ s, (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := fun X hX h0 => by
    have w754179 : X 1 0 = 0 := by simpa [τ₁.im_ne_zero] using congrArg Complex.im h0
    have w206190 : X 1 1 = 0 := by simpa [w754179] using h0
    simpa [Matrix.det_fin_two, w754179, w206190] using (hs X hX).1.1
  have hg : ∀ X ∈ s, Tendsto (g X) (𝓝[≠] τ₁) (𝓝 τ₂) := fun X hX => by
    rw [show (τ₂ : ℂ) = g X τ₁ from eq_div_of_mul_eq (hden X hX) (by rw [(hs X hX).1.2, mul_comm])]
    exact (ContinuousAt.div (f := fun w : ℂ => X 0 0 * w + X 0 1)
      (g := fun w : ℂ => X 1 0 * w + X 1 1) (by fun_prop) (by fun_prop)
      (hden X hX)).tendsto.mono_left nhdsWithin_le_nhds
  have hU : ∀ τ : ℍ, ∀ᶠ w in 𝓝 (τ : ℂ), 0 < w.im := fun τ =>
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hc : ∀ z : ℂ, 0 < z.im → ContinuousAt
      (fun x : ℂ × ℂ => R ψ (ofComplex x.1) (ofComplex x.2)) ((τ₁ : ℂ), z) := fun z hz => by
    simp only [h.w150139 hψ]
    exact tendsto_finsetSum _ fun i' _ => (tendsto_finsetSum _ fun i _ =>
      ((h.w796720 i _ τ₁.im_pos).continuousAt.tendsto.comp
        (continuous_fst.tendsto ((τ₁ : ℂ), z))).const_mul _).mul
      ((h.w796720 i' _ hz).continuousAt.tendsto.comp
        (continuous_snd.tendsto ((τ₁ : ℂ), z)))
  refine w575177 (l := 𝓝[≠] (τ₁ : ℂ)) s g _ isOpen_upperHalfPlaneSet τ₂.im_pos
    (f := fun w z => R ψ (ofComplex w) (ofComplex z))
    (fun w => (h.w623620 hψ _).differentiableOn)
    (h.w623620 hψ _ _ τ₂.im_pos) (fun z hz => ?_) (K := ‖R ψ τ₁ τ₂‖ + 1) ?_ hg ?_
  · simpa [Function.comp_def] using ((hc z hz).tendsto.comp
      ((Continuous.prodMk_left z).tendsto _)).mono_left nhdsWithin_le_nhds
  · refine (prod_mono_left _ nhdsWithin_le_nhds) ?_
    rw [← nhds_prod_eq]
    exact (hc _ τ₂.im_pos).norm.eventually (ge_mem_nhds (by simp))
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU τ₁),
      (eventually_all_finset s).mpr fun X hX => (hg X hX).eventually (hU τ₂),
      (eventually_all_finset s).mpr fun X hX => nhdsWithin_le_nhds (ContinuousAt.eventually_ne
        (g := fun w : ℂ => (X 1 0 : ℂ) * w + X 1 1) (by fun_prop) (hden X hX))]
      with w w713276 hw hz hd X₀ w640087
    have w120650 : ∀ X ∈ s, g X w = g X₀ w → w891620 X ⟨w, hw⟩ ⟨_, hz X₀ w640087⟩ := fun X hX w244328 =>
      ⟨(hs X hX).1.1, by rw [coe_mk, coe_mk, ← w244328, mul_div_cancel₀ _ (hd X hX)]⟩
    rw [ofComplex_apply_of_im_pos hw]
    refine w194664 hF h H hψ (fun X hX => ?_) (w120650 X₀ w640087 rfl)
    obtain ⟨hX, w244328⟩ := Finset.mem_filter.mp hX
    exact ⟨(hs X hX).1.1, fun h => (hs X hX).2 (Finset.mem_of_mem_filter _ h),
      w676280 (hs X hX).1 (hs X₀ w640087).1 (w120650 X hX w244328) (w120650 X₀ w640087 rfl) w713276⟩

end w387988

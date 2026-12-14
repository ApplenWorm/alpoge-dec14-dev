import P.M83199

noncomputable section

open MvPolynomial

namespace w439130.w705092.w151119

private def w854829 (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : ℝ :=
  ∑ m ∈ Δ.support, ((Δ.coeff m).natAbs : ℝ)

private lemma w988634 {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} {d : ℕ} (hΔ : Δ.IsHomogeneous d)
    (G : w042895 ℂ) {K : ℝ} (hG : ∀ m, ‖G.coeff m‖ ≤ K) :
    ‖v080867 Δ G‖ ≤ w854829 Δ * K ^ d := by
  unfold v080867
  rw [aeval_def, eval₂_eq, w854829, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  have w795580 : ∑ n ∈ m.support, m n = d := by
    have h := hΔ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  refine mul_le_mul (le_of_eq ?_) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  · simp [Nat.cast_natAbs]
  · calc ∏ n ∈ m.support, ‖G.coeff n ^ m n‖ ≤ ∏ n ∈ m.support, K ^ m n := by
          gcongr with n hn
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hG n) _
      _ = K ^ d := by rw [Finset.prod_pow_eq_pow_sum, w795580]

private lemma w319597 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : w042895 R) : v080867 Δ (map φ G) = φ (v080867 Δ G) := by
  simp only [v080867, aeval_def, hom_eval₂, coeff_map]
  congr 1
  exact RingHom.ext_int _ _

private lemma w364762 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : w042895 R)
    (y : Fin 3 → R) : eval (φ ∘ y) (map φ P) = φ (eval y P) := by
  rw [eval_map]
  change _ = φ (eval₂ (RingHom.id R) y P)
  rw [hom_eval₂, RingHom.comp_id]
  rfl

private lemma w310208 {P : w042895 ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (c : ℂ)
    (y : Fin 3 → ℂ) : eval (c • y) P = c ^ n * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : ∑ j, m j = n := by
    have h := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    w795580]
  ring

private lemma w333292 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (w641307 : w514921)
    (hδ : 3 ≤ δ) (hΔ : w900539 δ Δ) {G : w042895 ℂ} (hG : G.IsHomogeneous δ)
    (hc : ∀ m, ‖G.coeff m‖ ≤ 1) {x : Fin 3 → ℂ} {i : Fin 3} (hxi : x i = 1) (hx : eval x G = 0)
    (hg : ‖w466165 G x‖ ≤ 1) :
    ‖v080867 Δ G‖ ≤ 7 ^ (3 * (δ - 1) ^ 2) * w854829 Δ * ‖w466165 G x‖ ^ 2 := by
  set g := w466165 G x with w799495
  have hS0 : 0 ≤ w854829 Δ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases (norm_nonneg g).eq_or_lt with h0 | hpos
  · have hg0 : g = 0 := norm_eq_zero.mp h0.symm
    have h := (w641307 δ Δ hδ hΔ ℂ G x i ⊥ hG hxi (fun j => by simp [← w799495, hg0])).1 hx
    rw [pow_two, Ideal.bot_mul, Ideal.mem_bot] at h
    rw [h, norm_zero]
    positivity
  set r : ℝ := ‖g‖⁻¹ with w350856
  have hr1 : 1 ≤ r := (one_le_inv₀ hpos).mpr hg
  have hr0 : 0 < r := one_pos.trans_le hr1
  have w840286 : r * ‖g‖ = 1 := inv_mul_cancel₀ hpos.ne'
  set L : w042895 ℂ := ∑ j, C (g j) * X j with w842274
  set B : w042895 ℂ := L * X i ^ (δ - 1) with w332491
  set w517287 : w042895 (Polynomial ℂ) :=
    map Polynomial.C G - C (1 - Polynomial.X) * map Polynomial.C B with w885405
  set y : Fin 3 → Polynomial ℂ := Polynomial.C ∘ x with w198322
  have hL : eval x L = 0 := by
    have h := congrArg (eval x) hG.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, map_nsmul, hx, nsmul_zero] at h
    rw [← h]
    simp only [w842274, map_sum, map_mul, eval_C, eval_X, w799495, w466165]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hB : eval x B = 0 := by simp [w332491, hL]
  have w259668 : ∀ j, eval x (pderiv j B) = g j := by
    intro j
    rw [w332491, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hL, zero_mul,
      zero_add, map_pow, eval_X, hxi, one_pow, one_mul, w842274]
    simp [pderiv_X, Pi.single_apply]
  have w998525 : L.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin 3) (g j)).mul (isHomogeneous_X ℂ j)
  have w081617 : B.IsHomogeneous δ := by
    have h := w998525.mul (isHomogeneous_X_pow i (δ - 1))
    rwa [show 1 + (δ - 1) = δ by omega] at h
  have w112793 : w517287.IsHomogeneous δ := by
    have h := (isHomogeneous_C (Fin 3) (1 - Polynomial.X : Polynomial ℂ)).mul (w081617.map Polynomial.C)
    rw [zero_add] at h
    exact (hG.map Polynomial.C).sub h
  have w428092 : ∀ z : ℂ, map (Polynomial.evalRingHom z) w517287 = G - C (1 - z) * B := by
    intro z
    have hcomp : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by ext; simp
    simp [w885405, map_map, hcomp, map_id]
  have w107972 : ∀ z : ℂ, (v080867 Δ w517287).eval z = v080867 Δ (G - C (1 - z) * B) := by
    intro z
    rw [← w428092, w319597]
    rfl
  have hyi : y i = 1 := by simp [w198322, hxi]
  have w000881 : eval y w517287 = 0 := by
    simp only [w885405, map_sub, map_mul, eval_C, w198322, w364762, hx, hB, map_zero, mul_zero,
      sub_zero]
  have hgr : ∀ j, w466165 w517287 y j ∈ Ideal.span {(Polynomial.X : Polynomial ℂ)} := by
    intro j
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have h : Polynomial.eval 0 (w466165 w517287 y j) = eval x (pderiv j (G - C (1 - 0) * B)) := by
      have hy0 : (Polynomial.evalRingHom 0) ∘ y = x := by funext k; simp [w198322]
      rw [← w428092 0, pderiv_map]
      change Polynomial.evalRingHom 0 (eval y (pderiv j w517287)) = _
      rw [← w364762, hy0]
    rw [h, sub_zero, map_one, one_mul, map_sub, map_sub, w259668]
    change eval x (pderiv j G) - g j = 0
    rw [w799495]
    exact sub_self _
  obtain ⟨Q, hQ⟩ : (Polynomial.X ^ 2 : Polynomial ℂ) ∣ v080867 Δ w517287 := by
    have h := (w641307 δ Δ hδ hΔ (Polynomial ℂ) w517287 y i _ w112793 hyi hgr).1 w000881
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have hBc : ∀ n, ‖B.coeff n‖ ≤ 3 * ‖g‖ := by
    intro n
    have hB' : B = ∑ j, monomial (Finsupp.single j 1 + Finsupp.single i (δ - 1)) (g j) := by
      rw [w332491, w842274, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [X_pow_eq_monomial, X, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
    rw [hB', coeff_sum]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : Fin 3, ‖g‖ := Finset.sum_le_sum fun j _ => by
          rw [coeff_monomial]
          split_ifs
          exacts [norm_le_pi_norm g j, by simp]
      _ = 3 * ‖g‖ := by simp
  have hPz : ∀ z : ℂ, ‖z‖ ≤ r → ‖(v080867 Δ w517287).eval z‖ ≤ w854829 Δ * 7 ^ (3 * (δ - 1) ^ 2) := by
    intro z hz
    rw [w107972]
    refine w988634 hΔ.1 _ fun n => ?_
    rw [coeff_sub, coeff_C_mul]
    have w922698 : ‖1 - z‖ ≤ 1 + r := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖G.coeff n - (1 - z) * B.coeff n‖ ≤ ‖G.coeff n‖ + ‖1 - z‖ * ‖B.coeff n‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 1 + (1 + r) * (3 * ‖g‖) :=
          add_le_add (hc n) (mul_le_mul w922698 (hBc n) (norm_nonneg _) (by positivity))
      _ ≤ 7 := by nlinarith
  have hQb : ‖Q.eval 1‖ ≤ w854829 Δ * 7 ^ (3 * (δ - 1) ^ 2) / r ^ 2 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 r) Metric.isBounded_ball
      Q.differentiable.diffContOnCl (fun z hz => ?_) ?_
    · rw [frontier_ball _ hr0.ne'] at hz
      have hzr : ‖z‖ = r := by simpa using hz
      have h := hPz z hzr.le
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, hzr] at h
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [closure_ball _ hr0.ne']
      simpa using hr1
  have w313712 : v080867 Δ G = Q.eval 1 := by
    have h := w107972 1
    simp only [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      sub_self, map_zero, zero_mul, sub_zero] at h
    exact h.symm
  rw [w313712]
  refine hQb.trans (le_of_eq ?_)
  rw [w350856, inv_pow, div_inv_eq_mul]
  ring

private lemma w988879 {δ : ℕ} (hδ : 3 ≤ δ) : 3 * (3 * (δ - 1) ^ 2) + (3 * δ) ^ 5 ≤ (3 * δ) ^ 7 := by
  have h1 : (δ - 1) ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left (Nat.sub_le δ 1) 2
  have h2 : (3 * δ) ^ 2 ≤ (3 * δ) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 2 ≤ (3 * δ) ^ 2 := by nlinarith
  have h3 : 2 * (3 * δ) ^ 5 ≤ (3 * δ) ^ 7 :=
    calc 2 * (3 * δ) ^ 5 ≤ (3 * δ) ^ 2 * (3 * δ) ^ 5 := Nat.mul_le_mul_right _ h4
      _ = (3 * δ) ^ 7 := by ring
  have h5 : (3 * δ) ^ 2 = 9 * δ ^ 2 := by ring
  linarith

theorem w254707 : w328407 := by
  intro w641307 δ Δ hδ hΔ G x hG hc
  have hS : w854829 Δ ≤ 2 ^ (3 * δ) ^ 5 := by
    unfold w854829; exact_mod_cast hΔ.2.1
  have h1 : ‖v080867 Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 := by
    have h := w988634 hΔ.1 G hc
    rw [one_pow, mul_one] at h
    exact h.trans hS
  refine ⟨h1, fun hx h0 => ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxk : ‖x k‖ = 1 := le_antisymm (hx ▸ norm_le_pi_norm x k)
    (hx ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hk j (Finset.mem_univ _))
  have hu : x k ≠ 0 := by
    intro h; rw [h, norm_zero] at hxk; exact zero_ne_one hxk
  set y := (x k)⁻¹ • x with w198322
  have hyk : y k = 1 := by simp [y, hu]
  have hy : eval y G = 0 := by rw [w310208 hG, h0, mul_zero]
  have hcomp : ∀ j, ‖w466165 G y j‖ = ‖w466165 G x j‖ := by
    intro j
    change ‖eval y (pderiv j G)‖ = ‖eval x (pderiv j G)‖
    rw [w310208 hG.pderiv, norm_mul, norm_pow, norm_inv, hxk]
    simp
  have hnorm : ‖w466165 G y‖ = ‖w466165 G x‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (hcomp j).le.trans (norm_le_pi_norm _ j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (hcomp j).ge.trans (norm_le_pi_norm _ j))
  have w036682 : (7 : ℝ) ^ (3 * (δ - 1) ^ 2) * w854829 Δ ≤ 2 ^ (3 * δ) ^ 7 := by
    have h7 : (7 : ℝ) ^ (3 * (δ - 1) ^ 2) ≤ 2 ^ (3 * (3 * (δ - 1) ^ 2)) := by
      rw [pow_mul (2 : ℝ) 3]
      exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) ≤ 2 ^ 3) _
    calc (7 : ℝ) ^ (3 * (δ - 1) ^ 2) * w854829 Δ
        ≤ 2 ^ (3 * (3 * (δ - 1) ^ 2)) * 2 ^ (3 * δ) ^ 5 := mul_le_mul h7 hS (by
          exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = 2 ^ (3 * (3 * (δ - 1) ^ 2) + (3 * δ) ^ 5) := by rw [pow_add]
      _ ≤ 2 ^ (3 * δ) ^ 7 := pow_le_pow_right₀ (by norm_num) (w988879 hδ)
  rcases le_or_gt ‖w466165 G x‖ 1 with hle | hgt
  · have h := w333292 w641307 hδ hΔ hG hc hyk hy (hnorm ▸ hle)
    rw [hnorm] at h
    exact h.trans (mul_le_mul_of_nonneg_right w036682 (sq_nonneg _))
  · calc ‖v080867 Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 := h1
      _ ≤ 2 ^ (3 * δ) ^ 7 := pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ ≤ 2 ^ (3 * δ) ^ 7 * ‖w466165 G x‖ ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)

end w439130.w705092.w151119

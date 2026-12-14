import P.M96740
import P.M36192
import P.M43751

noncomputable section

open Set Filter Topology Metric Polynomial Matrix

namespace w439130.w705092.w823593

variable {k d : ℕ}

private def v376252 (b : ℂ × ℂ → Fin k → ℂ) (u : w209440 k d) (T : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum

private def v902823 (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (u : w209440 k d) (T : ℂ) : Fin k → ℂ :=
  fun a => ((u.F T).roots.map fun Y => e (T, Y) * b (T, Y) a).sum

private theorem w582937 {A : ℂ → Matrix (Fin k) (Fin k) ℂ} {T₀ : ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun T => A T i j) T₀) : DifferentiableAt ℂ (fun T => (A T).det) T₀ := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem w056350 {A : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → Fin k → ℂ} {T₀ : ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun T => A T i j) T₀) (w573381 : ∀ i, DifferentiableAt ℂ (fun T => v T i) T₀)
    (h : (A T₀).det ≠ 0) : DifferentiableAt ℂ (fun T => (A T)⁻¹ *ᵥ v T) T₀ := by
  have hadj : ∀ i j, DifferentiableAt ℂ (fun T => (A T).adjugate i j) T₀ := by
    intro i j
    simp only [Matrix.adjugate_apply]
    refine w582937 fun r c => ?_
    by_cases hr : r = j
    · subst hr; simp
    · simpa [Matrix.updateRow_ne hr] using hA r c
  rw [differentiableAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun j _ => ?_
  exact (((w582937 hA).inv h).mul (hadj i j)).mul (w573381 j)

private theorem w004440 {A : Matrix (Fin k) (Fin k) ℂ} {M : ℝ} (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ k.factorial * M ^ k := by
  rw [Matrix.det_apply']
  calc _ ≤ ∑ σ : Equiv.Perm (Fin k), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), M ^ k := by
        gcongr with σ
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
        rw [norm_mul, hs, one_mul, norm_prod]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin k, M := by
              gcongr with i; exact h _ _
          _ = M ^ k := by simp
    _ = _ := by simp [Fintype.card_perm]

private theorem w055682 (u : w209440 k d) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) {T : ℂ} {M : ℝ}
    (hsep : (u.F T).Separable) (w795580 : (u.F T).natDegree = k) (w557112 : (v376252 b u T).det ≠ 0)
    (hb : ∀ Y, (u.F T).IsRoot Y → ‖b (T, Y)‖ ≤ M ∧ ‖e (T, Y)‖ ≤ M) :
    (∀ Y, (u.F T).IsRoot Y → e (T, Y) = ∑ a, ((v376252 b u T)⁻¹ *ᵥ v902823 b e u T) a * b (T, Y) a) ∧
    ∀ a, ‖((v376252 b u T)⁻¹ *ᵥ v902823 b e u T) a‖ ^ 2 * ‖(v376252 b u T).det‖ ≤ ((k.factorial : ℝ) * M ^ k) ^ 2 := by
  set R := (u.F T).roots.toFinset with hR
  have hnd : (u.F T).roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : Fintype.card R = k := by
    rw [Fintype.card_coe, hR, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, w795580]
  let σ : Fin k ≃ R := (Fintype.equivFinOfCardEq hcard).symm
  have hsum : ∀ φ : ℂ → ℂ, ((u.F T).roots.map φ).sum = ∑ j, φ (σ j) := by
    intro φ
    have h1 : (u.F T).roots = R.val := by rw [hR, Multiset.toFinset_val, hnd.dedup]
    rw [h1, ← Finset.sum_eq_multiset_sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp σ fun y : R => φ y).symm
  let B : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j a => b (T, σ j) a
  let E : Fin k → ℂ := fun j => e (T, σ j)
  have hG : v376252 b u T = Bᵀ * B := by
    ext a a'
    simp only [v376252, Matrix.of_apply, hsum, Matrix.mul_apply, Matrix.transpose_apply, B]
  have w573381 : v902823 b e u T = Bᵀ *ᵥ E := by
    funext a
    simp only [v902823, hsum, Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, E, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have w925793 : (v376252 b u T).det = B.det ^ 2 := by
    rw [hG, Matrix.det_mul, Matrix.det_transpose]; ring
  have hB : B.det ≠ 0 := by
    intro h0; apply w557112; rw [w925793, h0]; ring
  have w955620 : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have w202103 : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have hg : (v376252 b u T)⁻¹ *ᵥ v902823 b e u T = B⁻¹ *ᵥ E := by
    rw [hG, w573381, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ w202103, Matrix.mul_one]
  rw [hg]
  refine ⟨fun Y hY => ?_, fun a => ?_⟩
  · have w297935 : Y ∈ R := by
      rw [hR, Multiset.mem_toFinset, Polynomial.mem_roots hsep.ne_zero]; exact hY
    obtain ⟨j, hj⟩ := σ.surjective ⟨Y, w297935⟩
    have hY' : Y = (σ j : ℂ) := by rw [hj]
    have h2 : B *ᵥ (B⁻¹ *ᵥ E) = E := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ w955620, Matrix.one_mulVec]
    have h3 := congrFun h2 j
    simp only [Matrix.mulVec, dotProduct, B, E, Matrix.of_apply] at h3
    rw [hY', ← h3]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · have w023342 : ∀ i j, ‖(B.updateCol a E) i j‖ ≤ M := by
      intro i j
      have hr : (u.F T).IsRoot (σ i : ℂ) := by
        have h' : (σ i : ℂ) ∈ (u.F T).roots.toFinset := (σ i).2
        exact (Polynomial.mem_roots hsep.ne_zero).1 (Multiset.mem_toFinset.1 h')
      by_cases hj : j = a
      · subst hj; simpa [E] using (hb _ hr).2
      · rw [Matrix.updateCol_ne hj]
        exact (norm_le_pi_norm (b (T, σ i)) j).trans (hb _ hr).1
    have hD := w004440 w023342
    have hga : (B⁻¹ *ᵥ E) a = (B.det)⁻¹ * (B.updateCol a E).det := by
      rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
        Matrix.cramer_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [hga, w925793, norm_mul, norm_pow, norm_inv, mul_pow, inv_pow, mul_assoc, mul_comm _ (‖B.det‖ ^ 2),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hB)), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hD 2

theorem w921831 : w555352 := by
  intro hP k d u O b e c M hk hO hc hu hz w557112
  obtain ⟨-, -, w169846⟩ := hP k d hk
  obtain ⟨w295639, hfin, -, w751357, w938110⟩ := w169846 u
  have w503040 : (v730958 u.2).Separable := hu.2
  have w713276 : ∀ T, (u.F T).Separable → (v730958 u.2).eval T ≠ 0 := by
    intro T hT h0
    obtain ⟨n, hn, hsum⟩ := hu.1 T
    have hnk : n = k := by
      have := (hn.and (w751357 T hT)).exists
      obtain ⟨r, h1, h2⟩ := this
      exact h1.symm.trans h2
    subst hnk
    have : (v730958 u.2).rootMultiplicity T = 0 := by omega
    rw [Polynomial.rootMultiplicity_eq_zero_iff] at this
    exact w503040.ne_zero (this h0)
  have w241315 : ∀ T ∈ O, (u.F T).Separable → (v376252 b u T).det ≠ 0 := by
    intro T hT hs h0
    have h1 := w557112 T hT hs
    have h2 : (Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det = 0 := h0
    rw [h2, norm_zero] at h1
    have : ‖(v730958 u.2).eval T‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc) (norm_nonneg _)
    exact w713276 T hs (norm_eq_zero.1 this)
  have w700477 : ∀ T ∈ O, (u.F T).Separable → ∀ Y, (u.F T).IsRoot Y → ‖b (T, Y)‖ ≤ M ∧ ‖e (T, Y)‖ ≤ M :=
    fun T hT hs Y hY => ⟨(hz (T, Y) ⟨hT, hs, hY⟩).2.1, (hz (T, Y) ⟨hT, hs, hY⟩).2.2.1⟩
  set g : ℂ → Fin k → ℂ := fun T => (v376252 b u T)⁻¹ *ᵥ v902823 b e u T with hg
  have hgd : DifferentiableOn ℂ g (O \ {T | ¬(u.F T).Separable}) := by
    intro T₀ hT₀
    have hs₀ : (u.F T₀).Separable := not_not.1 hT₀.2
    obtain ⟨W, hW, w939978, Y, w948063, w939600⟩ := w709884.w107435 hP hk u hs₀
    set R := (u.F T₀).roots.toFinset with hR
    have w041106 : W ∈ 𝓝 T₀ := hW.mem_nhds w939978
    have w432456 : ∀ y ∈ R, ∀ T ∈ W, (u.F T).IsRoot (Y y T) := by
      intro y hy T hT
      have hm : Y y T ∈ (u.F T).roots := by rw [(w939600 T hT).2]; exact Multiset.mem_map_of_mem _ hy
      exact (Polynomial.mem_roots (w939600 T hT).1.ne_zero).1 hm
    have w459568 : ∀ y ∈ R, (T₀, Y y T₀) ∈ u.w482450 O := fun y hy => ⟨hT₀.1, hs₀, w432456 y hy T₀ w939978⟩
    have w689599 : ∀ y ∈ R, DifferentiableAt ℂ (fun T => (T, Y y T)) T₀ := fun y hy =>
      differentiableAt_id.prodMk ((w948063 y hy).differentiableAt w041106)
    have w098717 : ∀ y ∈ R, ∀ a, DifferentiableAt ℂ (fun T => b (T, Y y T) a) T₀ := by
      intro y hy a
      have h1 : DifferentiableAt ℂ b (T₀, Y y T₀) := (hz _ (w459568 y hy)).1.differentiableAt
      exact differentiableAt_pi.1 (h1.comp T₀ (w689599 y hy)) a
    have w925119 : ∀ y ∈ R, ∀ᶠ T in 𝓝 T₀, e (T, Y y T) = e (T₀, Y y T₀) := by
      intro y hy
      have ht : Tendsto (fun T => (T, Y y T)) (𝓝 T₀) (𝓝[u.w482450 univ] (T₀, Y y T₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨(w689599 y hy).continuousAt.tendsto,
          Filter.mem_of_superset w041106 fun T hT => ⟨mem_univ _, (w939600 T hT).1, w432456 y hy T hT⟩⟩
      exact ht.eventually (hz _ (w459568 y hy)).2.2.2
    have w310528 : ∀ φ : ℂ → ℂ → ℂ, ∀ T ∈ W, ((u.F T).roots.map (φ T)).sum = ∑ y ∈ R, φ T (Y y T) := by
      intro φ T hT
      rw [(w939600 T hT).2, Multiset.map_map]
      rfl
    have hA : ∀ a a', DifferentiableAt ℂ (fun T => v376252 b u T a a') T₀ := by
      intro a a'
      have hd : DifferentiableAt ℂ (fun T => ∑ y ∈ R, b (T, Y y T) a * b (T, Y y T) a') T₀ :=
        DifferentiableAt.fun_sum fun y hy => (w098717 y hy a).mul (w098717 y hy a')
      refine hd.congr_of_eventuallyEq (Filter.mem_of_superset w041106 fun T hT => ?_)
      exact w310528 (fun T Y => b (T, Y) a * b (T, Y) a') T hT
    have w573381 : ∀ a, DifferentiableAt ℂ (fun T => v902823 b e u T a) T₀ := by
      intro a
      have hd : DifferentiableAt ℂ (fun T => ∑ y ∈ R, e (T₀, Y y T₀) * b (T, Y y T) a) T₀ :=
        DifferentiableAt.fun_sum fun y hy => (w098717 y hy a).const_mul _
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [w041106, (Filter.eventually_all_finset R).2 w925119] with T hT w706548
      rw [v902823, w310528 (fun T Y => e (T, Y) * b (T, Y) a) T hT]
      exact Finset.sum_congr rfl fun y hy => by rw [w706548 y hy]
    exact (w056350 hA w573381 (w241315 T₀ hT₀.1 hs₀)).differentiableWithinAt
  obtain ⟨f, hf, hfg⟩ := v091264.w783271 (K := ((k.factorial : ℝ) * M ^ k) ^ 2) w503040 hc hO
    hfin hgd (by
      intro T hT a
      have hs : (u.F T).Separable := not_not.1 hT.2
      have h1 := (w055682 u b e hs (w295639 T).2 (w241315 T hT.1 hs) (w700477 T hT.1 hs)).2 a
      have h2 : c * ‖(v730958 u.2).eval T‖ ≤ ‖(v376252 b u T).det‖ := w557112 T hT.1 hs
      calc c * ‖(v730958 u.2).eval T‖ * ‖g T a‖ ^ 2 ≤ ‖(v376252 b u T).det‖ * ‖g T a‖ ^ 2 := by gcongr
        _ ≤ _ := by rw [mul_comm]; exact h1)
  refine ⟨f, hf, fun z hz' => ?_⟩
  obtain ⟨w490566, hs, w432456⟩ := hz'
  rw [hfg z.1 ⟨w490566, not_not.2 hs⟩]
  exact (w055682 u b e hs (w295639 z.1).2 (w241315 z.1 w490566 hs) (w700477 z.1 w490566 hs)).1 z.2 w432456

end w439130.w705092.w823593

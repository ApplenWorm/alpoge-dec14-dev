import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w823593

variable {k d : ℕ}

private lemma w572725 (b : Fin d → ℂ) (n : ℕ) :
    (v730958 b).coeff n = if h : n < d then b ⟨n, h⟩ else if n = d then 1 else 0 := by
  simp only [v730958, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < d
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp [h, h.ne]
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (Fin.ext hn.symm) hi
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro i _
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (hn ▸ i.2) h

private lemma w736458 (b : Fin d → ℂ) : (v730958 b).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have h1 : ¬N < d := by omega
    have h2 : N ≠ d := by omega
    simp [w572725, h1, h2]
  · apply le_natDegree_of_ne_zero
    simp [w572725]

private lemma w750442 (κ : ℂ) (u : w209440 k d) :
    v730958 (w209440.v563462 κ u).2 = (v730958 u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, w736458, w572725, w572725]
  split_ifs with h h'
  · simp only [w209440.v563462]
    rw [← pow_mul]
    ring
  · simp [h']
  · simp

private lemma w626644 (u : w209440 k d) (T : ℂ) : (u.F T).natDegree = k := by
  have hle : (u.F T).natDegree ≤ k := by
    unfold w209440.F
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le _) (by simp))) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun p _ =>
      (natDegree_C_mul_X_pow_le _ _).trans p.1.2.is_lt.le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    simp only [w209440.F, coeff_add, coeff_sub, coeff_X_pow_self, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero fun p _ => by simp [p.1.2.is_lt.ne']]
    simp [hk.ne']

private lemma w868586 (κ x T Z : ℂ) {a b e : ℕ} (h : e + (a * k + b * (k + 1)) = k * (k + 1)) :
    κ ^ e * x * (κ ^ k * T) ^ a * (κ ^ (k + 1) * Z) ^ b = (κ ^ (k + 1)) ^ k * (x * T ^ a * Z ^ b) := by
  rw [← pow_mul, mul_comm (k + 1) k, ← h]
  ring

private lemma w320954 (κ T Z : ℂ) (u : w209440 k d) :
    eval (κ ^ (k + 1) * Z) ((w209440.v563462 κ u).F (κ ^ k * T)) = (κ ^ (k + 1)) ^ k * eval Z (u.F T) := by
  simp only [w209440.F, w209440.v563462, eval_add, eval_sub, eval_pow, eval_X, eval_C,
    eval_finsetSum, eval_mul]
  rw [mul_add ((κ ^ (k + 1)) ^ k), Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p _ => w868586 _ _ _ _ (Nat.sub_add_cancel p.2.le)

private lemma w414092 {κ : ℂ} (hκ : κ ≠ 0) (u : w209440 k d) (T : ℂ) :
    (w209440.v563462 κ u).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  refine Polynomial.funext fun W => ?_
  obtain ⟨Z, rfl⟩ : ∃ Z, W = κ ^ (k + 1) * Z := ⟨W / κ ^ (k + 1), by field_simp⟩
  rw [w320954, scaleRoots_eval_mul, w626644]

private lemma w535550 {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) :
    (p.scaleRoots s).Separable ↔ p.Separable := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hq : p.scaleRoots s ≠ 0 := scaleRoots_ne_zero hp s
  rw [← nodup_roots_iff_of_splits hq (IsAlgClosed.splits _),
    ← nodup_roots_iff_of_splits hp (IsAlgClosed.splits _), roots_scaleRoots _ (IsUnit.mk0 _ hs)]
  exact Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hs)

private lemma w386796 {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) (Y : ℂ) :
    (p.scaleRoots s).IsRoot (s * Y) ↔ p.IsRoot Y := by
  simp [IsRoot, scaleRoots_eval_mul, hs]

private def w787392 (k : ℕ) {κ : ℂ} (hκ : κ ≠ 0) : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  (Homeomorph.mulLeft₀ (κ ^ k) (pow_ne_zero _ hκ)).prodCongr
    (Homeomorph.mulLeft₀ (κ ^ (k + 1)) (pow_ne_zero _ hκ))

private lemma w390750 {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    w787392 k hκ z = (κ ^ k * z.1, κ ^ (k + 1) * z.2) := rfl

private lemma w472046 {κ : ℂ} (hκ : κ ≠ 0) (u : w209440 k d) (O : Set ℂ) (z : ℂ × ℂ) :
    w787392 k hκ z ∈ (w209440.v563462 κ u).w482450 O ↔ z ∈ u.w482450 ((κ ^ k * ·) ⁻¹' O) := by
  obtain ⟨T, Y⟩ := z
  simp only [w390750, w209440.w482450, Set.mem_ofPred_eq, mem_preimage]
  rw [w414092 hκ, w535550 (pow_ne_zero _ hκ), w386796 (pow_ne_zero _ hκ)]

private lemma w698814 {κ : ℂ} (hκ : κ ≠ 0) (u : w209440 k d) (O : Set ℂ) :
    (w209440.v563462 κ u).w482450 O = w787392 k hκ '' u.w482450 ((κ ^ k * ·) ⁻¹' O) := by
  ext w
  constructor
  · intro hw
    refine ⟨(w787392 k hκ).symm w, ?_, (w787392 k hκ).apply_symm_apply w⟩
    rw [← w472046 hκ, Homeomorph.apply_symm_apply]
    exact hw
  · rintro ⟨z, hz, rfl⟩
    exact (w472046 hκ u O z).2 hz

private lemma w463173 {a : ℂ} (ha : a ≠ 0) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' (ball (a * β) r \ {a * β}) = ball β (r / ‖a‖) \ {β} := by
  ext T
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, mem_singleton_iff, ← mul_sub, norm_mul,
    mul_right_inj' ha, lt_div_iff₀ ha', mul_comm ‖a‖]

private lemma w372161 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr ⟨h.continuous.connectedComponentsMap, h.symm.continuous.connectedComponentsMap,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.symm_apply_apply]
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.apply_symm_apply]

private lemma w526793 (e : ℂ × ℂ ≃ₜ ℂ × ℂ) (A : Set (ℂ × ℂ)) :
    Nat.card (ConnectedComponents (e '' A)) = Nat.card (ConnectedComponents A) :=
  (w372161 (e.image A)).symm

private lemma w413077 {c : ℝ} (hc : 0 < c) (P : ℝ → Prop) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), P (r / c)) ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), P r := by
  have w157548 : Tendsto (· / c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => div_pos hr hc⟩
    exact ((continuous_id.div_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (· * c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => mul_pos hr hc⟩
    exact ((continuous_id.mul_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  constructor
  · intro h
    filter_upwards [hmul.eventually h] with r hr
    simpa [mul_div_cancel_right₀ r hc.ne'] using hr
  · intro h
    exact w157548.eventually h

private lemma w602952 {κ : ℂ} (hκ : κ ≠ 0) (u : w209440 k d) (β : ℂ) (n : ℕ) :
    (w209440.v563462 κ u).w744116 (κ ^ k * β) n ↔ u.w744116 β n := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hcard : ∀ r : ℝ, Nat.card (ConnectedComponents ((w209440.v563462 κ u).w482450 (ball (κ ^ k * β) r \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.w482450 (ball β (r / ‖κ ^ k‖) \ {β}))) := by
    intro r
    rw [w698814 hκ, w463173 ha, w526793]
  unfold w209440.w744116
  simp only [hcard]
  exact w413077 (norm_pos_iff.mpr ha) fun r =>
    Nat.card (ConnectedComponents (u.w482450 (ball β r \ {β}))) = n

private lemma w709278 {κ : ℂ} (hκ : κ ≠ 0) (u : w209440 k d) (β : ℂ) :
    (v730958 (w209440.v563462 κ u).2).rootMultiplicity (κ ^ k * β) = (v730958 u.2).rootMultiplicity β := by
  rw [w750442, Polynomial.rootMultiplicity_scaleRoots]
  exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (pow_ne_zero k hκ)

private lemma w149017 {κ : ℂ} (hκ : κ ≠ 0) (u : w209440 k d) (β : ℂ) :
    (w209440.v563462 κ u).w192684 (κ ^ k * β) ↔ u.w192684 β := by
  simp only [w209440.w192684, w602952 hκ, w709278 hκ]

private lemma w784455 {κ : ℂ} (hκ : κ ≠ 0) (u : w209440 k d) :
    (w209440.v563462 κ u).v645707 ↔ u.v645707 := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  constructor
  · intro h β
    exact (w149017 hκ u β).1 (h _)
  · intro h β
    have := (w149017 hκ u (β / κ ^ k)).2 (h _)
    rwa [mul_div_cancel₀ _ ha] at this

private lemma w247536 {κ : ℂ} (hκ : κ ≠ 0) (u : w209440 k d) :
    (w209440.v563462 κ u).w767388 ↔ u.w767388 := by
  unfold w209440.w767388
  rw [w784455 hκ, w750442, w535550 (pow_ne_zero _ hκ)]

private lemma w251155 {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    (w787392 k hκ).symm z = ((κ ^ k)⁻¹ * z.1, (κ ^ (k + 1))⁻¹ * z.2) := rfl

private lemma w819638 {a : ℂ} (ha : ‖a‖ = 1) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' ball (a * β) r = ball β r := by
  ext T
  simp only [mem_preimage, mem_ball, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]

private lemma w748922 {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → w209440 k d} {β : ℂ}
    {b : ℂ × ℂ × ℂ → Fin k → ℂ} (hb : w209440.w012146 v β b) :
    w209440.w012146 (fun s => w209440.v563462 κ (v s)) (κ ^ k * β)
      (fun w => b (w.1, (w787392 k (norm_ne_zero_iff.mp (hκ ▸ one_ne_zero))).symm w.2)) := by
  have w336326 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ w336326
  have hb' : κ ^ (k + 1) ≠ 0 := pow_ne_zero _ w336326
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨χ, w298630, w549795, w000881⟩ := hb
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq ((κ ^ k) ^ d)⁻¹ two_pos
  have w038838 : ω ≠ 0 := by
    rintro rfl
    exact inv_ne_zero (pow_ne_zero d ha) (by simpa using hω.symm)
  have hβ : κ ^ k * β / κ ^ k = β := by field_simp
  refine ⟨fun w => ω * χ (w.1, w.2 / κ ^ k), ?_, ?_, ?_⟩
  · have w660186 : ContinuousAt (fun w : ℂ × ℂ => (w.1, w.2 / κ ^ k)) (0, κ ^ k * β) := by fun_prop
    exact continuousAt_const.mul (w298630.comp_of_eq w660186 (by simp only [hβ]))
  · simpa only [hβ] using mul_ne_zero w038838 w549795
  · filter_upwards [w000881] with s ⟨han, ⟨M, hM⟩, w557112⟩
    refine ⟨?_, ⟨M, ?_⟩, ?_⟩
    · intro z hz
      have hz' : (w787392 k w336326).symm z ∈ (v s).w482450 univ := by
        have := (w472046 w336326 (v s) univ ((w787392 k w336326).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [preimage_univ] at this
      have w660186 : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ => (w.1, (w787392 k w336326).symm w.2)) (s, z) := by
        simp only [w251155]
        exact analyticAt_fst.prod ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)))
      exact AnalyticAt.comp (g := b) (f := fun w : ℂ × ℂ × ℂ => (w.1, (w787392 k w336326).symm w.2))
        (han _ hz') w660186
    · intro z hz
      have hz' : (w787392 k w336326).symm z ∈ (v s).w482450 (ball β 1) := by
        have := (w472046 w336326 (v s) (ball (κ ^ k * β) 1) ((w787392 k w336326).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [w819638 hna] at this
      exact hM _ hz'
    · intro T hT
      obtain ⟨T₀, rfl⟩ : ∃ T₀, T = κ ^ k * T₀ := ⟨T / κ ^ k, by field_simp⟩
      have hF := w414092 w336326 (v s) T₀
      have hsep : ((v s).F T₀).Separable := by
        rwa [hF, w535550 hb'] at hT
      have hsum : ∀ a a' : Fin k,
          ((((w209440.v563462 κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (w787392 k w336326).symm (κ ^ k * T₀, Y)) a *
              b (s, (w787392 k w336326).symm (κ ^ k * T₀, Y)) a').sum) =
          ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        intro a a'
        rw [hF, roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hb'), Multiset.map_map]
        congr 2
        ext Y
        simp only [Function.comp_apply, w251155, inv_mul_cancel_left₀ ha,
          inv_mul_cancel_left₀ hb']
      have w841431 : (Matrix.of fun a a' : Fin k =>
          ((((w209440.v563462 κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (w787392 k w336326).symm (κ ^ k * T₀, Y)) a *
              b (s, (w787392 k w336326).symm (κ ^ k * T₀, Y)) a').sum)) =
          Matrix.of fun a a' : Fin k => ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        ext a a'
        exact hsum a a'
      show (Matrix.of fun a a' : Fin k =>
          ((((w209440.v563462 κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (w787392 k w336326).symm (κ ^ k * T₀, Y)) a *
              b (s, (w787392 k w336326).symm (κ ^ k * T₀, Y)) a').sum)).det =
        (v730958 (w209440.v563462 κ (v s)).2).eval (κ ^ k * T₀) * (ω * χ (s, κ ^ k * T₀ / κ ^ k)) ^ 2
      rw [w841431, w557112 T₀ hsep, w750442, scaleRoots_eval_mul, w736458,
        mul_div_cancel_left₀ _ ha, mul_pow, hω]
      field_simp

private lemma w211862 {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → w209440 k d}
    (h : w209440.w519440 fun s => w209440.v563462 κ (v s)) : w209440.w519440 v := by
  have w336326 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ w336326
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨β, n, hnorm, w751357, w098827, hsep⟩ := h
  obtain ⟨β₀, rfl⟩ : ∃ β₀, β = κ ^ k * β₀ := ⟨β / κ ^ k, by field_simp⟩
  refine ⟨β₀, n, fun β' hβ' => ?_, (w602952 w336326 _ _ _).mp w751357, ?_, fun b hb => ?_⟩
  · exact (w149017 w336326 _ _).mp (hnorm _ fun h => hβ' (mul_left_cancel₀ ha h))
  · rwa [w709278 w336326] at w098827
  · obtain ⟨c, hc, hr⟩ := hsep _ (w748922 hκ hb)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hr] with r hr z hz z' hz' w808970 hnot
    set e := w787392 k w336326 with he
    have hS : (w209440.v563462 κ (v 0)).w482450 (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) =
        e '' (v 0).w482450 (ball β₀ r \ {β₀}) := by
      rw [w698814 w336326, w463173 ha, hna, div_one]
    have hmem : ∀ w ∈ (v 0).w482450 (ball β₀ r \ {β₀}),
        e w ∈ (w209440.v563462 κ (v 0)).w482450 (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) :=
      fun w hw => hS ▸ mem_image_of_mem e hw
    have hout : e z' ∉ connectedComponentIn ((w209440.v563462 κ (v 0)).w482450
        (ball (κ ^ k * β₀) r \ {κ ^ k * β₀})) (e z) := by
      rw [hS, ← Homeomorph.image_connectedComponentIn e hz]
      rintro ⟨w, hw, hwe⟩
      exact hnot (e.injective hwe ▸ hw)
    have key := hr (e z) (hmem z hz) (e z') (hmem z' hz')
      (by simp only [he, w390750, w808970]) hout
    simpa only [Homeomorph.symm_apply_apply] using key

private lemma w350627 :
    AnalyticOnNhd ℂ (fun w : ℂ × w209440 k d => w209440.v563462 w.1 w.2) univ := by
  intro w _
  simp only [w209440.v563462]
  refine AnalyticAt.prod ?_ ?_
  · rw [analyticAt_pi_iff]
    intro p
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj p).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)
  · rw [analyticAt_pi_iff]
    intro i
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)

private lemma w955736 (u : w209440 k d) : w209440.v563462 1 u = u := by
  exact Prod.ext (funext fun p => by simp [w209440.v563462]) (funext fun i => by simp [w209440.v563462])

private lemma w374550 (κ κ' : ℂ) (u : w209440 k d) :
    w209440.v563462 (κ' * κ) u = w209440.v563462 κ' (w209440.v563462 κ u) := by
  exact Prod.ext (funext fun p => by simp only [w209440.v563462]; ring)
    (funext fun i => by simp only [w209440.v563462]; ring)

private lemma w032862 {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (r : ℂ) :
    (∏ i ∈ s, f i).scaleRoots r = ∏ i ∈ s, (f i).scaleRoots r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih]

private lemma w130360 (κ : ℂ) (u : w209440 k d) (y : Fin d → ℂ)
    (hy : v730958 u.2 = ∏ i, (X - C (y i))) : v730958 (w209440.v563462 κ u).2 = ∏ i, (X - C (κ ^ k * y i)) := by
  rw [w750442, hy, w032862]
  exact Finset.prod_congr rfl fun i _ => by rw [X_sub_C_scaleRoots, mul_comm]

theorem w124769 : w654139 := fun _ k d =>
  ⟨w350627, fun u κ => ⟨w955736 u, fun κ' => w374550 κ κ' u,
    fun y hy => w130360 κ u y hy,
    fun hκ => ⟨fun T => by rw [w414092 hκ, w535550 (pow_ne_zero _ hκ)],
      w784455 hκ u, w247536 hκ u⟩,
    fun hκ _ h => w211862 hκ h⟩⟩

end w439130.w705092.w823593

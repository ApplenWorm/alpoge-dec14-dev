import P.M28213

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w494574.w561867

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

private lemma w807842 (hS : w823593.w110070) (k d n : ℕ) :
    AnalyticOnNhd ℂ (fun w : ℂ × w490443 k d n => w.2.v563462 w.1) univ := by
  intro w _
  simp only [w490443.v563462]
  refine AnalyticAt.prod ?_ ?_
  · exact AnalyticAt.comp (g := fun p : ℂ × w209440 k d => w209440.v563462 p.1 p.2)
      (f := fun w : ℂ × w490443 k d n => (w.1, w.2.1)) ((hS k d).1 _ (mem_univ _))
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  · rw [analyticAt_pi_iff]
    intro i
    have hi : AnalyticAt ℂ (fun w : ℂ × w490443 k d n => w.2.2 i) w :=
      analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) i
    exact ((analyticAt_fst.pow _).mul (analyticAt_fst.comp hi)).prod ((analyticAt_fst.pow _).mul (analyticAt_snd.comp hi))

theorem w951156 : w504865 := fun C k d n => by
  have hS := C.w528839
  refine ⟨w807842 hS k d n, fun u κ => ⟨?_, fun κ' => ?_, fun hκ => ?_, fun hκ v w573381 => ?_⟩⟩
  · exact Prod.ext ((hS k d).2 u.1 1).1 (funext fun i => by simp [w490443.v563462])
  · exact Prod.ext (((hS k d).2 u.1 κ).2.1 κ')
      (funext fun i => Prod.ext (by simp only [w490443.v563462]; ring) (by simp only [w490443.v563462]; ring))
  · have w947525 := ((hS k d).2 u.1 κ).2.2.2.1 hκ
    refine ⟨and_congr w947525.2.1 ((w787392 k hκ).injective.of_comp_iff u.2),
      and_congr w947525.2.2 (and_congr (forall_congr' fun i => ?_)
        ((mul_right_injective₀ (pow_ne_zero k hκ)).of_comp_iff fun i => (u.2 i).1)),
      imp_congr w947525.2.1 (forall_congr' fun i => w947525.1 (u.2 i).1)⟩
    have h := w472046 hκ u.1 univ (u.2 i)
    rwa [preimage_univ] at h
  · have w336326 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
    exact ⟨((hS k d).2 u.1 κ).2.2.2.2 hκ (fun s => (v s).1) w573381.1,
      fun i h => w573381.2 i ((w149017 w336326 _ _).2 h)⟩

end w439130.w705092.w494574.w561867

import P.M96740

noncomputable section

open Set Filter Topology Polynomial

namespace w439130.w705092.w823593.w072589

attribute [local instance] arrowAction

private lemma w653102 {d : ℕ} {y : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable) : Function.Injective y := by
  have hroots : (∏ i, (X - C (y i))).roots = Finset.univ.val.map y := by
    rw [Finset.prod_eq_multiset_prod,
      show (fun i => X - C (y i)) = (fun a : ℂ => X - C a) ∘ y from rfl, ← Multiset.map_map,
      roots_multiset_prod_X_sub_C]
  have hnd := nodup_roots hsep
  rw [hroots, Fin.univ_val_map, Multiset.coe_nodup] at hnd
  exact List.nodup_ofFn.mp hnd

private lemma w713268 {d : ℕ} {y z : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable)
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) : ∃ σ : Equiv.Perm (Fin d), z = y ∘ σ := by
  have hy := w653102 hsep
  have hz := w653102 (h ▸ hsep)
  have hmem : ∀ i, ∃ j, y j = z i := by
    intro i
    have h0 : (∏ j, (X - C (z j))).eval (z i) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [← h, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    simp only [eval_sub, eval_X, eval_C] at hj
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  choose τ hτ using hmem
  have hτi : Function.Injective τ := fun i i' hii' => hz (by rw [← hτ, ← hτ, hii'])
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi), ?_⟩
  funext i
  simp [hτ]

private lemma w574149 {d : ℕ} (w266954 : w335791) (b : Fin d → ℂ) :
    ∃ y : Fin d → ℂ, v730958 b = ∏ i, (X - C (y i)) := by
  obtain ⟨w295639, w795580, -⟩ := w266954 d b
  have w749051 := (IsAlgClosed.splits (v730958 b)).eq_prod_roots_of_monic w295639
  have hcard : Multiset.card (v730958 b).roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, w795580]
  obtain ⟨l, hl⟩ := Quot.exists_rep (v730958 b).roots
  have hlen : l.length = d := by rw [← hcard, ← hl]; rfl
  subst hlen
  refine ⟨l.get, ?_⟩
  rw [Finset.prod_eq_multiset_prod,
    show (fun i => X - C (l.get i)) = (fun a : ℂ => X - C a) ∘ l.get from rfl, ← Multiset.map_map,
    Fin.univ_val_map, List.ofFn_get, w749051]
  congr
  exact hl.symm

private theorem w979707 (d : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ => continuous_pi fun _ => continuous_apply _⟩

private theorem w192620 (d : ℕ) :
    ProperlyDiscontinuousSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ _ => Set.toFinite _⟩

attribute [local instance] w979707 w192620

private lemma w251997 {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) :
    MulAction.stabilizer (Equiv.Perm (Fin d)) y = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  rw [MulAction.mem_stabilizer_iff] at hσ
  have hinv : σ⁻¹ = 1 := Equiv.ext fun i => hy (congrFun hσ i)
  exact inv_eq_one.mp hinv

private lemma w678482 {d : ℕ} (y : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    y ∘ σ ∈ MulAction.orbit (Equiv.Perm (Fin d)) y :=
  ⟨σ⁻¹, funext fun i => show y ((σ⁻¹)⁻¹ • i) = y (σ i) by rw [inv_inv]; rfl⟩

theorem w493685 (w266954 : w335791) {d : ℕ} {Ω : Set ℂ} (w976298 : Convex ℝ Ω)
    (w448214 : IsOpen Ω) {c : ℂ → Fin d → ℂ} (hc : ContinuousOn c Ω)
    (hsep : ∀ w ∈ Ω, (v730958 (c w)).Separable) :
    ∃ F : ℂ → Fin d → ℂ, ContinuousOn F Ω ∧ ∀ w ∈ Ω, v730958 (c w) = ∏ i, (X - C (F w i)) := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | w713276
  · exact ⟨0, continuousOn_empty _, fun _ h => h.elim⟩
  choose r hr using fun w => w574149 w266954 (c w)
  have w574525 : ∀ w ∈ Ω, (∏ i, (X - C (r w i))).Separable := fun w hw => hr w ▸ hsep w hw
  let p : (Fin d → ℂ) → Quotient (MulAction.orbitRel (Equiv.Perm (Fin d)) (Fin d → ℂ)) :=
    Quotient.mk _
  have hp : Continuous p := continuous_quotient_mk'
  have w511153 := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := Equiv.Perm (Fin d))
    (E := Fin d → ℂ)
  have : ContractibleSpace Ω := w976298.contractibleSpace w713276
  have : LocallyPathConnectedSpace Ω := w448214.locallyPathConnectedSpace
  have hγ : Continuous fun w : Ω => p (r w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hp.continuousAt.preimage_mem_nhds hU)
    have w752278 := (w266954 d (c w)).2.2.2.2 (r w) (hr w) δ hδ
    have w351557 : ContinuousAt (fun w' : Ω => c w') w :=
      (hc.continuousAt (w448214.mem_nhds w.2)).comp continuous_subtype_val.continuousAt
    filter_upwards [w351557.eventually w752278] with w' ⟨y', hy', hdist⟩
    obtain ⟨σ, hσ⟩ := w713268 (w574525 w' w'.2) ((hr w').symm.trans hy')
    have hpy : p (r w') = p y' := by
      rw [hσ]; exact (Quotient.sound (w678482 _ σ)).symm
    rw [Set.mem_preimage, hpy]
    exact hball (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨w₀, hw₀⟩ := w713276
  obtain ⟨F, ⟨-, hF⟩, -⟩ := w511153.existsUnique_continuousMap_lifts ⟨_, hγ⟩ (a₀ := ⟨w₀, hw₀⟩)
    (e₀ := r w₀) rfl fun w =>
      ⟨r w, w251997 (w653102 (w574525 w w.2)), rfl⟩
  refine ⟨fun w => if h : w ∈ Ω then F ⟨w, h⟩ else 0, ?_, fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    simp [Set.domRestrict]
  · have w168374 : p (F ⟨w, hw⟩) = p (r w) := congrFun hF ⟨w, hw⟩
    obtain ⟨σ, hσ⟩ := Quotient.exact w168374
    simp only [hw, ↓reduceDIte, ← hσ]
    rw [hr w]
    exact (Equiv.prod_comp σ⁻¹ fun i => X - C (r w i)).symm

theorem w030109 {d : ℕ} {Ω : Set ℂ} (w976298 : IsPreconnected Ω)
    {c F G : ℂ → Fin d → ℂ} (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (hsep : ∀ w ∈ Ω, (v730958 (c w)).Separable)
    (hFc : ∀ w ∈ Ω, v730958 (c w) = ∏ i, (X - C (F w i)))
    (w568790 : ∀ w ∈ Ω, v730958 (c w) = ∏ i, (X - C (G w i))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ w ∈ Ω, G w = F w ∘ σ := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, fun _ h => h.elim⟩
  have w703301 : ∀ w ∈ Ω, (∏ i, (X - C (F w i))).Separable := fun w hw => hFc w hw ▸ hsep w hw
  have w063764 : ∀ w ∈ Ω, ∃ σ : Equiv.Perm (Fin d), G w = F w ∘ σ := fun w hw =>
    w713268 (w703301 w hw) ((hFc w hw).symm.trans (w568790 w hw))
  let U : Equiv.Perm (Fin d) → Set ℂ := fun τ => {w | ∀ᶠ w' in 𝓝 w, w' ∈ Ω → G w' = F w' ∘ τ}
  have hUo : ∀ τ, IsOpen (U τ) := fun τ => isOpen_setOfPred_eventually_nhds
  have hcover : ∀ w ∈ Ω, ∃ τ, w ∈ U τ := by
    intro w hw
    obtain ⟨τ, hτ⟩ := w063764 w hw
    refine ⟨τ, ?_⟩
    have hinj := w653102 (w703301 w hw)
    have w965006 : ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → ∀ᶠ w' in 𝓝[Ω] w, G w' ≠ F w' ∘ τ' := by
      intro τ' w713276
      have hlim : Tendsto (fun w' => G w' - F w' ∘ τ') (𝓝[Ω] w) (𝓝 (G w - F w ∘ τ')) :=
        (hG w hw).sub
          (((continuous_pi fun i => continuous_apply (τ' i)).continuousAt).tendsto.comp (hF w hw))
      have w183632 : G w - F w ∘ τ' ≠ 0 := by
        rw [sub_ne_zero, hτ]
        intro heq
        exact w713276 (Equiv.ext fun i => hinj (congrFun heq i)).symm
      filter_upwards [hlim.eventually_ne w183632] with w' hw' heq
      exact hw' (by rw [heq, sub_self])
    have w264725 : ∀ᶠ w' in 𝓝[Ω] w, ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → G w' ≠ F w' ∘ τ' :=
      Filter.eventually_all.2 fun τ' => by
        by_cases h : τ' = τ
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · filter_upwards [w965006 τ' h] with w' hw' _ using hw'
    rw [eventually_nhdsWithin_iff] at w264725
    filter_upwards [w264725] with w' hw' w007868
    obtain ⟨τ', hτ'⟩ := w063764 w' w007868
    by_cases h : τ' = τ
    · rw [hτ', h]
    · exact (hw' w007868 τ' h hτ').elim
  have huniq : ∀ w ∈ Ω, ∀ τ τ', w ∈ U τ → w ∈ U τ' → τ = τ' := by
    intro w hw τ τ' h h'
    have hinj := w653102 (w703301 w hw)
    exact Equiv.ext fun i => hinj (congrFun ((h.self_of_nhds hw).symm.trans (h'.self_of_nhds hw)) i)
  obtain ⟨τ₀, w242663⟩ := hcover w₀ hw₀
  refine ⟨τ₀, fun w hw => ?_⟩
  have w660186 : ∀ w ∈ Ω, w ∈ U τ₀ := by
    by_contra w373821
    push Not at w373821
    obtain ⟨w₁, hw₁, w648043⟩ := w373821
    obtain ⟨τ₁, hτ₁⟩ := hcover w₁ hw₁
    have w713276 : τ₁ ≠ τ₀ := fun h => w648043 (h ▸ hτ₁)
    have hsub : Ω ⊆ U τ₀ ∪ ⋃ τ ∈ {τ | τ ≠ τ₀}, U τ := by
      intro w hw
      obtain ⟨τ, hτ⟩ := hcover w hw
      by_cases h : τ = τ₀
      · exact Or.inl (h ▸ hτ)
      · exact Or.inr (mem_biUnion h hτ)
    obtain ⟨w, hw, w886888, hwv⟩ := w976298 (U τ₀) (⋃ τ ∈ {τ | τ ≠ τ₀}, U τ) (hUo τ₀)
      (isOpen_biUnion fun τ _ => hUo τ) hsub ⟨w₀, hw₀, w242663⟩ ⟨w₁, hw₁, mem_biUnion w713276 hτ₁⟩
    obtain ⟨τ, hτ, w635425⟩ := mem_iUnion₂.mp hwv
    exact hτ (huniq w hw τ τ₀ w635425 w886888)
  exact (w660186 w hw).self_of_nhds hw

end w439130.w705092.w823593.w072589

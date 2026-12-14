import Mathlib
import P.M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w920401

open Filter Topology Set

lemma w901396 {A Q : Type} [Fintype Q] (r : A → Q → Prop) (P : Finset A) (B : ℕ)
    (h : ∀ a ∈ P, ∃ q, r a q) (hB : ∀ q, ∀ P' ⊆ P, (∀ a ∈ P', r a q) → P'.card ≤ B) :
    P.card ≤ Fintype.card Q * B := by
  classical
  refine (Finset.card_le_card (t := Finset.univ.biUnion fun q => P.filter fun a => r a q)
    fun a ha => ?_).trans (Finset.card_biUnion_le_card_mul _ _ _ fun q _ =>
      hB q _ (Finset.filter_subset _ _) fun a ha => (Finset.mem_filter.1 ha).2)
  obtain ⟨q, hq⟩ := h a ha
  exact Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, Finset.mem_filter.2 ⟨ha, hq⟩⟩

lemma w236340 {G G' : ℝ → ℝ} {b t : ℝ} (hG : ∀ s ∈ Icc 0 b, HasDerivAt G (G' s) s)
    (hpos : ∀ s ∈ Ico 0 b, G s = 0 → 0 < G' s) (h0 : G 0 = 0) (ht : t ∈ Ioo 0 b) : G t ≠ 0 := by
  intro hz
  have h1 := image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => (0 : ℝ)) (f' := fun _ => 0)
    (a := 0) (b := b) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) (B := G) (B' := G')
    h0.ge (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hG s (Ico_subset_Icc_self hs)).hasDerivWithinAt) fun s hs h => hpos s hs h.symm
  have h2 : IsLocalMin G t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [hz]; exact h1 hs
  exact (hpos t ⟨ht.1.le, ht.2⟩ hz).ne' (h2.hasDerivAt_eq_zero (hG t (Ioo_subset_Icc_self ht)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma w943200.v029875 {f : w523590 ι} (h : w943200 f) : Differentiable ℝ f := (h 1).differentiable (by simp)

lemma w556633 (hA : w655437) {v : ι → w523590 ι} {s f : w523590 ι} {γ : ℝ → ι → ℝ} {a b t : ℝ}
    (hγ : w062698 v s γ a b) (ht : t ∈ Icc a b) (hf : Differentiable ℝ f) :
    HasDerivAt (fun t => f (γ t)) (w269440 v f (γ t) / s (γ t)) t := by
  have h1 := (hf (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
  have e : (fun j => v j (γ t) / s (γ t)) = (s (γ t))⁻¹ • fun j => v j (γ t) := by
    ext j; simp [div_eq_inv_mul]
  rw [e, map_smul, ← (hA.1 ι [] 0 0).2.2.2.2.2.1, smul_eq_mul, ← div_eq_inv_mul] at h1
  exact h1

lemma w009811 (hA : w655437) (L : List (w523590 ι)) (D : ℕ) (c : ℝ) : (fun _ => c : w523590 ι) ∈ W L ^ D := by
  simpa using (hA.1 ι L 0 D).2.2.2.2.1 (MvPolynomial.C c) (by simp)

omit [Fintype ι] [DecidableEq ι] in
lemma w145432 (L : List (w523590 ι)) (i : ι) : (fun x => x i : w523590 ι) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

lemma w366608 (hA : w655437) (hE : w196070) {L : List (w523590 ι)} {D B : ℕ} (h2 : 2 ≤ D)
    (w898539 : ∀ f ∈ W L ^ D, w943200 f)
    (hK : ∀ (H : ι → w523590 ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ w799124 H p) → P.card ≤ B)
    {H v : ι → w523590 ι} {a j : ι} {g J : w523590 ι} {ε : ℝ} (hH : ∀ i, i ≠ a → H i ∈ W L ^ D)
    (w573381 : ∀ i, w943200 (v i)) (w291978 : v j * v j ∈ W L ^ D) (w013285 : ∀ i, i ≠ a → w269440 v (H i) = 0)
    (w064394 : ∀ f x, w269440 v f x ≠ 0 → w799124 (Function.update H a f) x) (hg : Differentiable ℝ g)
    (hε : ε ≠ 0) (w513829 : J ∈ W L ^ D) (w605446 : ∀ z, g z = 0 → J z = ε * w269440 v g z)
    (P : Finset (ι → ℝ))
    (hP : ∀ p ∈ P, (∀ i, i ≠ a → H i p = 0) ∧ g p = 0 ∧ 0 < J p ∧ v j p ≠ 0) : P.card ≤ 3 * B := by
  classical
  have w672845 := (hA.1 ι [] 0 0).2.2.2.2.2.1
  set R : ℝ := 1 + ∑ p ∈ P, ∑ i, p i * p i with hR
  set h : Fin 3 → w523590 ι :=
    ![J, v j * v j, (fun _ => R) - ∑ i, (fun x => x i : w523590 ι) * fun x => x i] with hh
  have h3 : ∀ x, h 2 x = R - ∑ i, x i * x i := fun x => by simp [hh]
  have hW : ∀ k, h k ∈ W L ^ D := fun k => by
    fin_cases k
    · exact w513829
    · exact w291978
    · refine Submodule.sub_mem _ (w009811 hA L D R) (Submodule.sum_mem _ fun i _ =>
        (hA.1 ι L 0 2).1 D h2 ?_)
      rw [pow_two]
      exact Submodule.mul_mem_mul (w145432 L i) (w145432 L i)
  have hs : w269440 v (fun x => x j) = v j := by
    ext x
    rw [w672845, (hasFDerivAt_apply j x).fderiv]
    rfl
  have hsq : ∀ x : ι → ℝ, 0 ≤ ∑ i, x i * x i := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨η, hη, hex⟩ := (hE ι v w573381).2 (Fin 3) h (fun x => x j) P (fun k => w898539 _ (hW k))
    (fun k => contDiff_apply ℝ ℝ j)
    (isBounded_iff_forall_norm_le.2 ⟨R + 1, fun x hx => by
      have h4 := hx 2
      rw [h3] at h4
      refine (pi_norm_le_iff_of_nonneg (by linarith [hsq x])).2 fun i => ?_
      have h5 := Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]⟩)
    (fun x hx => by rw [hs]; exact mul_self_pos.1 (hx 1))
    fun p hp k => by
      fin_cases k
      · exact (hP p hp).2.2.1
      · exact mul_self_pos.2 (hP p hp).2.2.2
      · show 0 < h 2 p
        rw [h3]
        linarith [Finset.single_le_sum (f := fun p : ι → ℝ => ∑ i, p i * p i) (fun p _ => hsq p) hp]
  rw [hs] at hex
  choose! γ a' b ha hb h0 w351038 w660186 hout using hex
  have hsub : ∀ p ∈ P, ∀ t ∈ Icc 0 (b p), t ∈ Icc (a' p) (b p) := fun p hp t ht =>
    ⟨(ha p hp).le.trans ht.1, ht.2⟩
  have hinj : ∀ p ∈ P, ∀ p' ∈ P, γ p (b p) = γ p' (b p') → b p' ≤ b p → p = p' := by
    intro p hp p' hp' he hle
    have h4 := (hE ι v w573381).1 (v j) (γ p) (fun t => γ p' (t - (b p - b p'))) (b p - b p') (b p) (w573381 j)
      (fun t ht => w351038 p hp t (hsub p hp t ⟨by linarith [ht.1], ht.2⟩))
      (fun t ht => by
        have := w351038 p' hp' (t - (b p - b p')) (hsub p' hp' _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        exact ⟨this.1, this.2.comp_sub_const t _⟩)
      (by simp only [sub_sub_cancel]; exact he) (by linarith [hb p' hp'])
    simp only [sub_self, h0 p' hp'] at h4
    rcases (sub_nonneg.2 hle).eq_or_lt with h5 | h5
    · rw [← h5, h0 p hp] at h4; exact h4
    · refine absurd ?_ (w236340 (b := b p) (t := b p - b p')
        (G := fun t => ε * (v j (γ p t) * g (γ p t)))
        (fun s hs => ((w556633 hA (w351038 p hp) (hsub p hp s hs) (w573381 j).v029875).mul
          (w556633 hA (w351038 p hp) (hsub p hp s hs) hg)).const_mul ε) (fun s hs hz => ?_) ?_
        ⟨h5, by linarith [hb p' hp']⟩)
      · simp only [h4, (hP p' hp').2.1, mul_zero]
      · have w911673 := (w351038 p hp s (hsub p hp s (Ico_subset_Icc_self hs))).1
        have h7 : g (γ p s) = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left hε)).resolve_left w911673
        simp only [h7, mul_zero, zero_add, mul_div_cancel₀ _ w911673, ← w605446 _ h7]
        exact hη.trans (w660186 p hp s ⟨(ha p hp).trans_le hs.1, hs.2⟩ 0)
      · simp only [h0 p hp, (hP p hp).2.1, mul_zero]
  refine w901396 (Q := Fin 3) (fun p k => h k (γ p (b p)) = η ∧ w269440 v (h k) (γ p (b p)) ≠ 0) P B
    (fun p hp => hout p hp _ (Or.inr rfl)) fun k P' hP' hk => ?_
  rw [← Finset.card_image_of_injOn (f := fun p => γ p (b p)) fun p hp p' hp' he =>
    (le_total (b p') (b p)).elim (hinj p (hP' hp) p' (hP' hp') he)
      fun hle => (hinj p' (hP' hp') p (hP' hp) he.symm hle).symm]
  refine hK (Function.update H a fun x => h k x - η) _ (fun i => ?_) fun z hz => ?_
  · rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
      exact Submodule.sub_mem _ (hW k) (w009811 hA L D η)
    · rw [Function.update_of_ne hi]; exact hH i hi
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
  have hp' := hP' hp
  refine ⟨fun i => ?_, w064394 _ _ ?_⟩
  · rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
      exact sub_eq_zero.2 (hk p hp).1
    · rw [Function.update_of_ne hi]
      have h4 : ∀ s ∈ Icc 0 (b p), HasDerivAt (fun t => H i (γ p t)) 0 s := fun s hs => by
        simpa only [w013285 i hi, Pi.zero_apply, zero_div] using
          w556633 hA (w351038 p hp') (hsub p hp' s hs) (w898539 _ (hH i hi)).v029875
      have h5 := constant_of_has_deriv_right_zero
        (fun s hs => (h4 s hs).continuousAt.continuousWithinAt)
        (fun s hs => (h4 s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (b p)
        ⟨(hb p hp').le, le_rfl⟩
      simpa only [h0 p hp', (hP p hp').1 i hi] using h5
  · have := (hk p hp).2
    rwa [w672845, ← fderiv_sub_const η, ← w672845] at this

theorem w016417 : w655437 → w196070 → w428756 := by
  classical
  intro hA hE N q D B hK ι _ _ L H P hN hq hC hH hP
  obtain _ | ⟨φ, L⟩ := L
  · simp at hq
  obtain ⟨hC, hφ, hφ'⟩ := hC
  have w366310 : Differentiable ℝ φ := w943200.v029875 hφ
  have hcard : Fintype.card (Option ι) = N + 1 := by rw [Fintype.card_option, hN]
  set L' : List (w523590 (Option ι)) := L.map (pull some) with hL'
  have hC' : v887503 D L' := ((hA.1 ι L D D).2.2.2.2.2.2.1 hC).2.2.2 _ some
  set D' := 4 * (N + 2) * (D + 1) with hD'
  have hc := (hA.1 (Option ι) L' D D).2.2.2.2.2.2.1 hC'
  have w898539 : ∀ k, ∀ f ∈ W L' ^ k, w943200 f := fun k f hf =>
    (((hA.1 (Option ι) L' D k).2.2.2.2.2.2.2 hc.1).1 f hf).1
  have hmono : ∀ k, k ≤ D' → W L' ^ k ≤ W L' ^ D' := fun k => (hA.1 (Option ι) L' D k).1 D'
  have w065424 : D ≤ D' := by rw [hD']; nlinarith
  set lift : (ι → ℝ) → Option ι → ℝ := fun x o => o.elim (φ x) x with hlift
  choose G hG w415612 using fun i => (hA.1 ι L D D).2.2.2.1 φ (H i) (hH i)
  choose Q hQ hQe using fun j => (hA.1 ι L D D).2.2.2.1 φ (v592540 j φ) (hφ' j)
  set H' : Option ι → w523590 (Option ι) := fun o => o.elim 0 G with w837062
  have w242998 : ∀ o, o ≠ none → H' o ∈ W L' ^ D := fun o ho => by
    cases o with
    | none => exact absurd rfl ho
    | some i => exact hG i
  obtain ⟨v, w573381, w013285, w064394⟩ := ((hA.1 (Option ι) L' D D).2.2.2.2.2.2.2 hc.1).2 H' none w242998
  rw [hcard] at w573381
  set g : w523590 (Option ι) := fun z => z none - φ fun i => z (some i) with hg
  have hgd := fun z : Option ι → ℝ => show HasFDerivAt g _ z from
    (hasFDerivAt_apply (𝕜 := ℝ) none z).sub ((w366310 _).hasFDerivAt.comp z
      (hasFDerivAt_pi.2 fun i => hasFDerivAt_apply (some i) z))
  have hgf : ∀ z ξ, fderiv ℝ g z ξ = ξ none - fderiv ℝ φ (fun i => z (some i)) fun i => ξ (some i) :=
    fun z ξ => by rw [(hgd z).fderiv]; rfl
  set J : w523590 (Option ι) := v none - ∑ j, v (some j) * Q j with w513829
  have w929143 : J ∈ W L' ^ D' := by
    refine Submodule.sub_mem _ (hmono _ (by rw [hD']; nlinarith) (w573381 none))
      (Submodule.sum_mem _ fun j _ => hmono ((N + 1) * (D + D) + D) (by rw [hD']; nlinarith) ?_)
    rw [pow_add]
    exact Submodule.mul_mem_mul (w573381 _) (hQ j)
  have w605446 : ∀ z, g z = 0 → J z = w269440 v g z := fun z hz => by
    have e : (fun o : Option ι => o.elim (φ fun i => z (some i)) fun i => z (some i)) = z := by
      ext o
      cases o with
      | none => exact (sub_eq_zero.1 hz).symm
      | some i => rfl
    rw [(hA.1 (Option ι) [] 0 0).2.2.2.2.2.1, hgf,
      ← (hA.1 ι [] 0 0).2.2.2.2.2.1 (fun j _ => v (some j) z) φ]
    simp only [w513829, w269440, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hQe, e]
  have hg0 : ∀ p, g (lift p) = 0 := fun p => sub_self _
  have w632629 : ∀ p ∈ P, J (lift p) ≠ 0 := fun p hp => by
    rw [w605446 _ (hg0 p), ← w064394]
    intro ξ hξ
    have h1 := hξ none
    rw [Function.update_self, hgf, sub_eq_zero] at h1
    have hl : HasFDerivAt lift (ContinuousLinearMap.pi fun o : Option ι =>
        o.elim (fderiv ℝ φ p) fun i => ContinuousLinearMap.proj i) p :=
      hasFDerivAt_pi.2 fun o => by
        cases o with
        | none => exact (w366310 p).hasFDerivAt
        | some i => exact hasFDerivAt_apply i p
    have h2 := (hP p hp).2 (fun i => ξ (some i)) fun i => by
      have h3 := hξ (some i)
      rw [Function.update_of_ne (Option.some_ne_none i)] at h3
      rw [show H i = G i ∘ lift from funext (w415612 i),
        (((w898539 _ _ (hG i)).v029875 (lift p)).hasFDerivAt.comp p hl).fderiv,
        ContinuousLinearMap.comp_apply, ← h3]
      congr 1
      ext o
      cases o with
      | none => exact h1.symm
      | some i => rfl
    ext o
    cases o with
    | none => rw [h1, h2, map_zero]; rfl
    | some i => exact congrFun h2 i
  have hli : Function.Injective lift := fun x y h => funext fun i => congrFun h (some i)
  refine (w901396 (Q := Bool × Option ι)
    (fun p c => 0 < (if c.1 then (1 : ℝ) else -1) * J (lift p) ∧ v c.2 (lift p) ≠ 0) P (3 * B)
    (fun p hp => ?_) fun c P' hP' hc' => ?_).trans (le_of_eq ?_)
  · obtain ⟨j, hj⟩ : ∃ j, v j (lift p) ≠ 0 := by
      by_contra h0
      push Not at h0
      exact w632629 p hp (by simp [w513829, h0])
    rcases lt_or_gt_of_ne (w632629 p hp) with h | h
    · exact ⟨(false, j), by simpa using h, hj⟩
    · exact ⟨(true, j), by simpa using h, hj⟩
  · rw [← Finset.card_image_of_injective P' hli]
    refine w366608 hA hE (L := L') (D := D') (by rw [hD']; nlinarith) (w898539 D')
      (fun H P h1 h2 => hK (Option ι) L' H P hcard (by simpa [hL'] using hq) (hc.2.1 D' w065424) h1 h2)
      (H := H') (v := v) (a := none) (j := c.2) (g := g) (ε := if c.1 then (1 : ℝ) else -1)
      (J := (if c.1 then (1 : ℝ) else -1) • J) (fun o ho => hmono D w065424 (w242998 o ho))
      (fun o => w898539 _ _ (w573381 o))
      (hmono ((N + 1) * (D + D) + (N + 1) * (D + D)) (by rw [hD']; nlinarith) ?_) w013285
      (fun f x => (w064394 f x).2) (fun z => (hgd z).differentiableAt) (by split_ifs <;> norm_num)
      (Submodule.smul_mem _ _ w929143) (fun z hz => by rw [← w605446 z hz]; rfl) _ fun z hz => ?_
    · rw [pow_add]
      exact Submodule.mul_mem_mul (w573381 _) (w573381 _)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      refine ⟨fun o ho => ?_, hg0 p, (hc' p hp).1, (hc' p hp).2⟩
      cases o with
      | none => exact absurd rfl ho
      | some i => exact (w415612 i p).symm.trans ((hP p (hP' hp)).1 i)
  · rw [Fintype.card_prod, Fintype.card_bool, hcard]; ring

end w920401

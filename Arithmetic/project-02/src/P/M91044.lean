import P.M45104

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w494574.w570755
open w541206 (w569116 w371391)
open w742786 (w486150 shift)

private theorem w541129 (p : ℕ → ℂ) (c : ℂ) (y : ℂ⸨X⸩) : v080867 p (c • y) = c * v080867 p y := by
  simp only [v080867, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, mul_finsum]

private theorem w626644 {k d : ℕ} (hk : 0 < k) (v : w209440 k d) (T : ℂ) : (v.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : v167553 k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.2)
  have hF : v.F T = X ^ k + (-C (T ^ (k + 1)) + ∑ p : v167553 k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    simp only [w209440.F]
    ring
  rw [hF, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private theorem w414092 {k d : ℕ} (κ : ℂ) (v : w209440 k d) (T : ℂ) (hk : 0 < k) :
    (v.v563462 κ).F (κ ^ k * T) = (v.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, w626644 hk]
  simp only [w209440.F, w209440.v563462, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', w681963⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have w354342 : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, w354342]
    ring
  · simp

private theorem w535550 {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem w472046 {k d : ℕ} {κ : ℂ} (hκ : κ ≠ 0) (hk : 0 < k) (v : w209440 k d) (z : ℂ × ℂ) :
    (κ ^ k * z.1, κ ^ (k + 1) * z.2) ∈ (v.v563462 κ).w482450 univ ↔ z ∈ v.w482450 univ := by
  have hk₂ := pow_ne_zero (k + 1) hκ
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [mem_univ, true_and]
  rw [w414092 κ v _ hk, w535550 hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]

private theorem v419449 {A : Subalgebra ℂ ℂ⸨X⸩} (c : ℂ) (y : A) : ((c • y : A) : ℂ⸨X⸩) = c • (y : ℂ⸨X⸩) := by
  have h : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, HahnSeries.C_mul_eq_smul]

private def w752135 {g : ℕ} {C C' : w569116 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.v463352 C' μ Φ) :
    C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

private theorem w742303 {g : ℕ} {C C' : w569116 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.v463352 C' μ Φ)
    (y : C.ring) : (w752135 h y : ℂ⸨X⸩) = Φ y := rfl

theorem w011478 : w932736 := by
  intro e k d n κ u hk
  have hκ : (κ : ℂ) ≠ 0 := κ.ne_zero
  have w890153 := e.w049599 k d κ u.1 hκ hk
  have w062385 : Function.Injective fun x : ℂ => (κ : ℂ) ^ k * x := mul_right_injective₀ (pow_ne_zero k hκ)
  have w058902 : Function.Injective fun x : ℂ => (κ : ℂ) ^ (k + 1) * x :=
    mul_right_injective₀ (pow_ne_zero (k + 1) hκ)
  have w269974 : (u.v563462 κ).2 = Prod.map (fun x : ℂ => (κ : ℂ) ^ k * x) (fun x : ℂ => (κ : ℂ) ^ (k + 1) * x) ∘ u.2 :=
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.1.v563462 κ).v645707 ∧ _ ↔ u.1.v645707 ∧ _
    rw [w890153.2.1, w269974, (Function.Injective.prodMap w062385 w058902).of_comp_iff]
  · change (u.1.v563462 κ).w767388 ∧ _ ↔ u.1.w767388 ∧ _
    exact and_congr (and_congr w890153.2.1 w890153.1)
      (and_congr (forall_congr' fun i => w472046 hκ hk u.1 (u.2 i)) (w062385.of_comp_iff fun i => (u.2 i).1))
  · intro g M M' Φ a a' b b' hg hM hM' hiso
    have hg' : 2 * g ≤ k + 1 := hg.trans k.le_succ
    have w446032 := e.w357698 g ℂ M.tow569116 hM.1
    have w138200 := e.w357698 g ℂ M'.tow569116 hM'.1
    have w557215 := fun i => ((e.points ℂ g M.tow569116 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 M'.tow569116 _ Φ hM'.1 hiso.1
    have huniq : ∀ i p', w884527 M'.tow569116 p' → (∀ j, M.val i j = v080867 p' (Φ (M.f j))) → p' = M'.val i :=
      fun i p' hp' h => (w557215 i).1.unique ⟨hp', h⟩ ⟨hM'.2 i, hiso.2 i⟩
    have w107972 : ∀ i, ∀ y ∈ M.ring, v080867 (M.val i) y = v080867 (M'.val i) (Φ y) :=
      fun i => (w557215 i).2 _ (hM'.2 i) (hiso.2 i)
    have E := (w752135 hiso.1).toRingEquiv
    refine ⟨⟨fun h => ⟨?_, fun i j hij => h.2 (funext fun l => by rw [hiso.2 i l, hiso.2 j l, hij])⟩,
      fun h => ⟨?_, fun i j hij => h.2 (huniq i (M'.val j) (hM'.2 j) fun l => by rw [hij]; exact hiso.2 j l).symm⟩⟩,
      fun w064575 w397925 hu => ⟨fun φ f hφ hf => ?_, fun i => ?_⟩⟩
    · have := h.1
      exact .of_equiv E
    · have := h.1
      exact .of_equiv E.symm
    · have w584886 : w371391 k φ.1 := ((w446032.2.2.2.1 k hg φ.1).2 ⟨a, hφ⟩).2
      have hfm : w371391 (k + 1) f.1 := ((w446032.2.2.2.1 (k + 1) hg' f.1).2 ⟨a', hf⟩).2
      have hb := ((w138200.2.2.2.1 k hg _).2 ⟨b, rfl⟩).1
      have hb' := ((w138200.2.2.2.1 (k + 1) hg' _).2 ⟨b', rfl⟩).1
      refine w890153.2.2 _ _ (w752135 hiso.1) φ f ⟨_, hb⟩ ⟨_, hb'⟩ w584886 hfm (Subtype.ext ?_) (Subtype.ext ?_)
        (hu.1 _ _ rfl rfl)
      · rw [w742303, hφ, w064575, v419449]
      · rw [w742303, hf, w397925, v419449]
    · have ha := ((w446032.2.2.2.1 k hg _).2 ⟨a, rfl⟩).1
      have ha' := ((w446032.2.2.2.1 (k + 1) hg' _).2 ⟨a', rfl⟩).1
      change ((κ : ℂ) ^ k * (u.2 i).1, (κ : ℂ) ^ (k + 1) * (u.2 i).2) = _
      rw [w107972 i _ ha, w107972 i _ ha', w064575, w397925, w541129, w541129, hu.2 i]

end w439130.w705092.w494574.w570755

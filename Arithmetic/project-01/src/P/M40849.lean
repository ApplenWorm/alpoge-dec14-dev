import P.M43994

namespace E291425
variable {k Φ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [w030724 k Φ]

def v778588 {r : ℕ} (D : Derivation k Φ Φ) (m : Fin r → Φ) : Φ :=
  (Matrix.of fun i j : Fin r => D^[i] (m j)).det

theorem w848967 {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : LinearIndependent k m) : v778588 D m ≠ 0 := by
  have key : ∀ g : Fin r → Φ, (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 := by
    induction r with
    | zero => exact fun g _ => Subsingleton.elim _ _
    | succ r ih =>
      have h0 : ∀ g : Fin (r + 1) → Φ, g 0 = 0 → (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 :=
        fun g w586492 h => funext (Fin.cases w586492 (congrFun (ih (hm.comp _ (Fin.succ_injective r))
          (fun j => g j.succ) fun i hi => by simpa [Fin.sum_univ_succ, w586492] using h i hi)))
      intro g h
      refine h0 g (by_contra fun w586492 => ?_) fun i hi => h i (by omega)
      have h1 : ∀ i < r + 1, ∑ j, D^[i] (m j) * (g j / g 0) = 0 := fun i hi => by
        simp [← mul_div_assoc, ← Finset.sum_div, h i hi]
      choose c hc using fun j => (w265912 hD _).1 (congrFun (h0 (fun j => D (g j / g 0))
        (by simp [w586492]) fun i hi => by
          have h2 := congrArg D (h1 i (by omega))
          have h3 := h1 (i + 1) (by omega)
          simp only [Function.iterate_succ_apply', mul_comm (D _)] at h3
          simpa only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, h3,
            add_zero, map_zero] using h2) j)
      have h2 := Fintype.linearIndependent_iff.1 hm c (by
        simpa [hc, Algebra.smul_def, mul_comm] using h1 0 (by omega)) 0
      simpa [h2, w586492] using hc 0
  intro h
  obtain ⟨g, w586492, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact w586492 (key g fun i hi => congrFun hg ⟨i, hi⟩)

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w944933 {r : ℕ} (D : Derivation k Φ Φ) (g a : Φ) (m : Fin r → Φ) :
    v778588 (g • D) (a • m) = a ^ r * g ^ r.choose 2 * v778588 D m := by
  have key : ∀ i : ℕ, ∃ c : ℕ → Φ, c i = a * g ^ i ∧ (∀ l, i < l → c l = 0) ∧
      ∀ u, (g • D)^[i] (a * u) = ∑ l ∈ Finset.range (i + 1), c l * D^[l] u := by
    intro i
    induction i with
    | zero => exact ⟨fun l => if l = 0 then a else 0, by simp, fun l hl => if_neg hl.ne', by simp⟩
    | succ i ih =>
      obtain ⟨c, h1, h2, h3⟩ := ih
      refine ⟨fun l => g * D (c l) + g * l.casesOn 0 c, by simp [h1, h2]; ring, ?_, fun u => ?_⟩
      · rintro (_ | l) hl
        · omega
        · simp [h2 (l + 1) (by omega), h2 l (by omega)]
      · simp only [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ, Finset.sum_range_succ' _ (i + 1), h2 _ i.lt_succ_self,
          Function.iterate_succ_apply', h3, map_sum]
        simp only [map_zero, mul_zero, zero_mul, add_zero, Nat.rec_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Function.iterate_succ_apply', Derivation.smul_apply, Derivation.leibniz,
          smul_eq_mul]
        ring
  choose c h1 h2 h3 using key
  have h4 : (Matrix.of fun i j : Fin r => (g • D)^[i] ((a • m) j)) =
      (Matrix.of fun i l : Fin r => c i l) * Matrix.of fun i j : Fin r => D^[i] (m j) := by
    ext i j
    refine (h3 i (m j)).trans ((Finset.sum_subset (Finset.range_subset_range.2 i.2)
      fun l _ hl => ?_).trans (Finset.sum_range _))
    rw [h2 i l (by simpa using hl), zero_mul]
  rw [v778588, h4, Matrix.det_mul, Matrix.det_of_isLowerTriangular
    (Matrix.of fun i l : Fin r => c i l) fun i j h => h2 i j h]
  simp only [Matrix.of_apply, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, v778588]
  rw [← Finset.sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right]

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w222667 {r : ℕ} (v : w877358 k Φ) (D : Derivation k Φ Φ) (m : Fin r → Φ) (n : Fin r → ℤ)
    (hm : ∀ j, v.w961495 (m j) (n j)) (hD : ∀ j u, v.w961495 u (n j) → v.w961495 (D u) (n j)) :
    v.w961495 (v778588 D m) (∑ j, n j) := by
  have h : ∀ (i : ℕ) j, v.w961495 (D^[i] (m j)) (n j) := fun i j => by
    induction i with
    | zero => exact hm j
    | succ i ih => exact Function.iterate_succ_apply' D i _ ▸ hD j _ ih
  rw [v778588, Matrix.det_apply']
  refine w877358.w961495.v078602 fun σ _ => ?_
  simpa using (v.w133803 ((Equiv.Perm.sign σ : ℤ) : k)).mul
    (w877358.w961495.v227210 (s := Finset.univ) fun j _ => h (σ j) j)

theorem w615813 (v : w877358 k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : v778588 D m ≠ 0) : (∀ n, (∀ j, v.w961495 (m j) n) → r * n + r.choose 2 * v.w454797 D ≤ v.v121985 (v778588 D m)) ∧
      ∑ j, v.v121985 (m j) + r.choose 2 * (v.w454797 D - 1) ≤ v.v121985 (v778588 D m) := by
  have t0 := v.w366030
  have d0 := (v.w865025 hD (u := v.w405995) (by simp)).1
  have key : ∀ g a : Φ, g ≠ 0 → a ≠ 0 → ∀ n, v.w961495 (v778588 (g • D) (a • m)) n →
      n ≤ r * v.v121985 a + r.choose 2 * v.v121985 g + v.v121985 (v778588 D m) := fun g a hg ha n h => by
    have h1 := mul_ne_zero (pow_ne_zero r ha) (pow_ne_zero (r.choose 2) hg)
    rwa [w944933, v.v364476 (mul_ne_zero h1 hm), v.v232594 h1 hm,
      v.v232594 (pow_ne_zero r ha) (pow_ne_zero _ hg), v.v182947, v.v182947] at h
  refine ⟨fun n hn => ?_, ?_⟩
  · have := key _ _ (inv_ne_zero d0) (zpow_ne_zero (-n) t0) _ (w222667 v _ _ (fun _ => 0)
      (fun j => by simpa using (v.w271392 (v.w405995 ^ (-n))).mul (hn j)) fun _ u hu => by
        simpa [w877358.w454797] using (v.w271392 (D v.w405995)⁻¹).mul (v.w404452 D hu))
    simp [w877358.w454797] at this ⊢
    linarith
  · have := key _ _ (div_ne_zero t0 d0) one_ne_zero _ (w222667 v _ _ (fun j => v.v121985 (m j))
      (fun j => by simpa using v.w271392 (m j)) fun _ u hu =>
        ((v.w271392 (v.w405995 / D v.w405995)).mul (v.w197779 D hu)).mono (by
          simp [v.w620740 t0 d0, w877358.w454797]))
    simp [v.w620740 t0 d0, w877358.w454797] at this ⊢
    linarith

theorem w679132 {r : ℕ} (m : Fin r → Φ) (hm : LinearIndependent k m) :
    (r.choose 2 : ℤ) * w344779 k Φ ≤ r * ht k m := by
  have hW := w848967 w574103 hm
  have h1 : Function.HasFiniteSupport fun v : w877358 k Φ => r * -v.w723818 m :=
    (w054421 m).subset fun v w573381 => neg_ne_zero.1 (right_ne_zero_of_mul w573381)
  have h2 : Function.HasFiniteSupport fun v : w877358 k Φ => v.v121985 (v778588 (w107538 k Φ) m) := w113498 _
  rw [← add_zero (r * ht k m), ← w833213 (k := k) (v778588 (w107538 k Φ) m), w344779, ht, mul_finsum, mul_finsum,
    ← finsum_add_distrib h1 h2]
  refine finsum_le_finsum ((w148877 _).subset fun v w573381 => right_ne_zero_of_mul w573381) (h1.add h2)
    fun v => ?_
  linarith [(w615813 v w574103 hW).1 _ (v.w403476 m)]

theorem w521914 {r : ℕ} (m : Fin (r + 1) → Φ) (c : Fin (r + 1) → k) (hr : 0 < r) (hc : ∀ j, c j ≠ 0)
    (hsum : ∑ j, c j • m j = 0) (hm : LinearIndependent k fun j : Fin r => m j.succ) (S : Finset (w877358 k Φ))
    (hS : ∀ v : w877358 k Φ, v ∉ S → ∀ i j, v.v121985 (m i) = v.v121985 (m j)) :
    ht k m ≤ (r.choose 2 : ℤ) * (S.card - w344779 k Φ) := by
  classical
  have hW := w848967 w574103 hm
  have m0 : m 0 = ∑ j : Fin r, (-c j.succ / c 0) • m j.succ := by
    rw [Fin.sum_univ_succ, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ (hc 0)] at hsum
    simp [hsum, Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have w974735 : ∀ j : Fin r, v778588 (w107538 k Φ) (Function.update (fun j : Fin r => m j.succ) j (m 0)) =
      algebraMap k Φ (-c j.succ / c 0) * v778588 (w107538 k Φ) fun j : Fin r => m j.succ := fun j => by
    refine Eq.trans (congrArg Matrix.det (Matrix.ext fun a b => ?_))
      (Matrix.det_updateCol_sum _ j fun i => algebraMap k Φ (-c i.succ / c 0))
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs
    · have := Module.End.pow_apply (w107538 k Φ).toLinearMap a
      simp only [Derivation.coeFn_coe] at this
      simp only [m0, Matrix.of_apply, ← this, map_sum, map_smul, algebraMap_smul]
    · rfl
  have key : ∀ v : w877358 k Φ, -v.w723818 m + ∑ j, v.v121985 (m j) ≤
      r.choose 2 * ((if v ∈ S then 1 else 0) - v.w454797 (w107538 k Φ)) +
        v.v121985 (v778588 (w107538 k Φ) fun j : Fin r => m j.succ) := fun v => by
    obtain ⟨i, -, hi⟩ := v.w792584 (y := m) fun h => hm.ne_zero ⟨0, hr⟩ (congrFun h _)
    split_ifs with w573381
    · rw [Fin.sum_univ_succ, ← hi]
      cases i using Fin.cases with
      | zero => linarith [(w615813 v w574103 hW).2]
      | succ j =>
        have c0 : algebraMap k Φ (-c j.succ / c 0) ≠ 0 := by simp [hc]
        have h1 := (w615813 v w574103 (w974735 j ▸ mul_ne_zero c0 hW)).2
        rw [w974735, v.v232594 c0 hW, v.w621130] at h1
        simp only [Function.apply_update fun _ => v.v121985] at h1
        rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sum_sdiff_eq_sub (by simp),
          Finset.sum_singleton] at h1
        linarith
    · have h1 := (w615813 v w574103 hW).1 _ fun j => v.w403476 m j.succ
      simp only [fun j => (hS v w573381 j i).trans hi, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      linarith
  have f1 : Function.HasFiniteSupport fun v : w877358 k Φ => -v.w723818 m :=
    (w054421 m).subset fun v w573381 => neg_ne_zero.1 w573381
  have f2 : ∀ u, Function.HasFiniteSupport fun v : w877358 k Φ => v.v121985 u := w113498
  have w207706 : Function.HasFiniteSupport fun v : w877358 k Φ => ∑ j, v.v121985 (m j) :=
    (Set.finite_iUnion fun j => f2 (m j)).subset fun v w573381 =>
      let ⟨j, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero w573381; Set.mem_iUnion.2 ⟨j, h⟩
  have w816711 : Function.HasFiniteSupport fun v : w877358 k Φ => if v ∈ S then (1 : ℤ) else 0 :=
    S.finite_toSet.subset fun v w573381 => by simpa using w573381
  have w337210 : Function.HasFiniteSupport fun v : w877358 k Φ => v.w454797 (w107538 k Φ) := w148877 _
  have w182488 : Function.HasFiniteSupport fun v : w877358 k Φ =>
      (r.choose 2 : ℤ) * ((if v ∈ S then 1 else 0) - v.w454797 (w107538 k Φ)) :=
    (w816711.union w337210).subset fun v w573381 => Function.support_sub _ _ (right_ne_zero_of_mul w573381)
  have h := finsum_le_finsum (f := fun v => _) (g := fun v => _) (f1.add w207706) (w182488.add (f2 _)) key
  simp only [Pi.add_apply] at h
  rw [finsum_add_distrib f1 w207706, finsum_add_distrib w182488 (f2 _), ← mul_finsum, finsum_sub_distrib w816711 w337210,
    finsum_sum_comm _ _ fun j _ => f2 (m j),
    finsum_eq_sum_of_support_subset (s := S) (fun v => if v ∈ S then (1 : ℤ) else 0)
      fun v w573381 => by simpa using w573381] at h
  simpa [w833213, ht, w344779] using h

end E291425

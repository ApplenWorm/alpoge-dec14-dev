import Mathlib
import P.M24674
import P.M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.E

namespace w062303

open MvPolynomial w733392.G

section Deriv

variable {n : ℕ}

theorem w783429 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (pderiv j g).support) : d + Finsupp.single j 1 ∈ g.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  rw [mem_support_iff]
  intro h
  apply hd
  rw [h, zero_mul]

theorem w178565 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).vars ⊆ g.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, w759487⟩ := hi
  refine ⟨d + Finsupp.single j 1, w783429 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at w759487 ⊢
  rw [Finsupp.add_apply]
  omega

theorem w209902 (d : Fin n →₀ ℕ) (j : Fin n) (k : ℕ) :
    ((d + Finsupp.single j k).sum fun _ e => e) = (d.sum fun _ e => e) + k := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem w585398 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).totalDegree ≤ g.totalDegree - 1 := by
  refine Finset.sup_le fun d hd => ?_
  have h := le_totalDegree (w783429 hd)
  rw [w209902] at h
  omega

theorem w245653 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : w796539 j g)
    (h1 : 1 ≤ g.totalDegree) :
    w796539 j (pderiv j g) ∧ (pderiv j g).totalDegree = g.totalDegree - 1 := by
  obtain ⟨w573381, hc⟩ := hg
  have hc' : (pderiv j g).coeff (Finsupp.single j (g.totalDegree - 1)) ≠ 0 := by
    rw [coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel h1]
    refine mul_ne_zero hc ?_
    rw [Finsupp.single_eq_same]
    omega
  have w795580 : (pderiv j g).totalDegree = g.totalDegree - 1 := by
    refine le_antisymm (w585398 j g) ?_
    have h := le_totalDegree (mem_support_iff.mpr hc')
    rwa [Finsupp.sum_single_index rfl] at h
  refine ⟨⟨(w178565 j g).trans w573381, ?_⟩, w795580⟩
  rw [w795580]
  exact hc'

theorem w684366 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : w796539 j g) :
    ∀ k, k ≤ g.totalDegree →
      w796539 j ((⇑(pderiv j))^[k] g) ∧ ((⇑(pderiv j))^[k] g).totalDegree = g.totalDegree - k
  | 0, _ => ⟨hg, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := w684366 hg k (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := w245653 h1 (by omega)
    exact ⟨h3, by omega⟩

theorem w709372 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) : ∀ k,
    w061632 ((⇑(pderiv j))^[k] g) ≤ g.totalDegree ^ k * w061632 g ∧
      ((⇑(pderiv j))^[k] g).totalDegree ≤ g.totalDegree
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := w709372 j g k
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := w338205 (Fin n) j ((⇑(pderiv j))^[k] g)
    refine ⟨h3.trans ?_, h4.trans h2⟩
    calc ((⇑(pderiv j))^[k] g).totalDegree * w061632 ((⇑(pderiv j))^[k] g)
        ≤ g.totalDegree * (g.totalDegree ^ k * w061632 g) := Nat.mul_le_mul h2 h1
      _ = g.totalDegree ^ (k + 1) * w061632 g := by ring

end Deriv

theorem v847862 (T : ℕ) (h : 2 ≤ T) : T + 1 + 1 ≤ 2 ^ T := by
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
  have := @Nat.lt_two_pow_self s
  rw [pow_succ]
  omega

theorem w367014 (δ : ℕ) (hδ : 1024 ≤ δ) : 1024 ≤ δ ^ 20000 :=
  hδ.trans (Nat.le_self_pow (by norm_num) δ)

theorem w280173 (δ : ℕ) (hδ : 1024 ≤ δ) :
    (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000)) ≤
      2 ^ (δ ^ 50000) := by
  have hT := w367014 δ hδ
  have h2 := v847862 (δ ^ 20000) (by omega)
  have w466447 : δ ^ 20000 * δ ^ 20000 = δ ^ 40000 := by rw [← pow_add]
  have h1 : δ ^ 20000 ≤ δ ^ 40000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 3 * δ ^ 40000 ≤ δ ^ 50000 :=
    calc 3 * δ ^ 40000 ≤ δ * δ ^ 40000 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (40000 + 1) := (pow_succ' δ 40000).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000))
      ≤ (2 ^ (δ ^ 20000)) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (2 ^ (δ ^ 20000)) ^ (δ ^ 20000)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _))
    _ = 2 ^ (δ ^ 20000 * δ ^ 20000 + (δ ^ 20000 + δ ^ 20000 * δ ^ 20000)) := by
        rw [pow_add, pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w139305 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ (δ ^ 50000) := by
  have hT := w367014 δ hδ
  have h2 := v847862 (δ ^ 20000) (by omega)
  have e1 : δ ^ 20000 * δ = δ ^ (20000 + 1) := (pow_succ δ 20000).symm
  have h4 : δ ≤ δ ^ (20000 + 1) := Nat.le_self_pow (by norm_num) δ
  have h5 : 2 * δ ^ (20000 + 1) ≤ δ ^ 50000 :=
    calc 2 * δ ^ (20000 + 1) ≤ δ * δ ^ (20000 + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (20000 + 1 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ δ * (2 ^ (δ ^ 20000)) ^ δ :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _)
    _ = 2 ^ (δ + δ ^ 20000 * δ) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w125208 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ (δ ^ 50000) := by
  have hT := w367014 δ hδ
  have h2 := v847862 (δ ^ 20000) (by omega)
  have h5 : δ * δ ^ 20000 ≤ δ ^ 50000 :=
    calc δ * δ ^ 20000 = δ ^ (20000 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w911673 : 2 * δ ^ 20000 ≤ δ * δ ^ 20000 := Nat.mul_le_mul_right _ (by omega)
  have h7 : δ ≤ δ ^ 20000 := Nat.le_self_pow (by norm_num) δ
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ δ * 2 ^ (δ ^ 20000) := Nat.mul_le_mul le_rfl h2
    _ = 2 ^ (δ + δ ^ 20000) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w912780 {F : Type} [Field F] (h1b : w316281) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvPolynomial (Fin 10) ℤ) :
    aeval (fun i => aeval ξ (w028712 j c i)) (bind₁ (w381272 j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have hf : (fun i => aeval (fun i => aeval ξ (w028712 j c i)) (w381272 j c i)) = ξ := by
    funext i
    have e := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
    rw [bind₁_X_right] at e
    exact (aeval_bind₁ ξ (w028712 j c) (w381272 j c i)).symm.trans (by rw [e, aeval_X])
  rw [hf]

theorem w034791 {σ : Type} (f : σ → MvPolynomial (Fin 10) ℤ) (φ : MvPolynomial σ ℤ)
    (hφ : φ.IsHomogeneous 1) (hf : ∀ i, (f i).IsHomogeneous 1) : (bind₁ f φ).IsHomogeneous 1 := by
  have h := hφ.eval₂ (algebraMap ℤ (MvPolynomial (Fin 10) ℤ)) f
    (fun r => by rw [algebraMap_eq]; exact isHomogeneous_C _ r) hf
  rw [one_mul] at h
  exact h

theorem w398039 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (w381272 j c i).IsHomogeneous 1 := by
  unfold w381272
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).add h
  · exact isHomogeneous_X ℤ i

theorem w074683 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (w028712 j c i).IsHomogeneous 1 := by
  unfold w028712
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).sub h
  · exact isHomogeneous_X ℤ i

theorem w117332 (i : Fin 10) : w061632 (X i : MvPolynomial (Fin 10) ℤ) = 1 := by
  rw [X, w688363.w594352]
  rfl

theorem w008763 {F : Type} [Field F] [CharZero F] (δ : ℕ) (ξ : Fin 10 → F) :
    w597018 0 δ ξ := by
  intro G hG w573381 _
  have hd : G.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
    have hs0 : s = 0 := by
      ext i
      by_contra h
      have hi : i ∈ G.vars := (mem_vars_iff_mem_support i).2 ⟨s, hs, Finsupp.mem_support_iff.mpr h⟩
      have := w573381 hi
      simp [w515026] at this
    rw [hs0]
    simp
  have hG' := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : G.coeff 0 ≠ 0 := fun h => hG (by rw [hG', h, map_zero])
  rw [hG', aeval_C]
  simpa using hc

theorem v791119 (w984677 : w138863) (h1b : w316281) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (z δ : ℕ) (hz : z + 1 ≤ 10) (hδ : 1024 ≤ δ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (hS : w960950 x (z + 1) δ ξ lam mu m) (hm : ∀ j : Fin 10, z + 1 ≤ j.val → w061632 (m j) ≤ 2 ^ δ)
    (hl : ∀ i, w061632 (lam i) ≤ 2 ^ δ ∧ w061632 (mu i) ≤ 2 ^ δ) (hng : ¬ w597018 (z + 1) δ ξ) :
    ∃ (w005195 : Fin 10 → F) (w952561 mu' m' : Fin 10 → MvPolynomial (Fin 10) ℤ),
      w960950 x z (δ ^ 50000) w005195 w952561 mu' m' ∧
        (∀ j : Fin 10, z ≤ j.val → w061632 (m' j) ≤ 2 ^ (δ ^ 50000)) ∧
        ∀ i, w061632 (w952561 i) ≤ 2 ^ (δ ^ 50000) ∧ w061632 (mu' i) ≤ 2 ^ (δ ^ 50000) := by
  classical
  obtain ⟨-, ⟨hlh, w371883, hlm, hml⟩, hx, w631905, w307406⟩ := hS
  unfold w597018 at hng
  push_neg at hng
  obtain ⟨G, w736210, w405861, ⟨w779249, w875819⟩, hGξ⟩ := hng
  have hT : v821188 δ = δ ^ 20000 := by unfold v821188; rfl
  rw [hT] at w779249 w875819
  have w172458 := w367014 δ hδ
  obtain ⟨w271445, hj0⟩ : ∃ w271445 : Fin 10, w271445.val = z := ⟨⟨z, by omega⟩, rfl⟩
  have w075897 : G.vars ⊆ v746011 w271445 := by
    intro i hi
    have h := w405861 hi
    simp only [w515026, v746011, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [Fin.le_def]
    omega
  obtain ⟨c, hcb, -, -, hlead⟩ := w984677 10 w271445 G w736210 w075897 ℚ 1 0 (Or.inl one_ne_zero)
  have w787745 : ∀ i, c i ≤ δ ^ 20000 + 1 := fun i => (hcb i).trans (by omega)
  have E := h1b 10 w271445 c (δ ^ 20000 + 1) w787745
  obtain ⟨w005195, w474137⟩ : ∃ w005195 : Fin 10 → F, w005195 = fun i => aeval ξ (w028712 w271445 c i) := ⟨_, rfl⟩
  have w107972 : ∀ P, aeval w005195 (bind₁ (w381272 w271445 c) P) = aeval ξ P := by
    intro P
    rw [w474137]
    exact w912780 h1b w271445 c _ w787745 ξ P
  set H := bind₁ (w381272 w271445 c) G with w736681
  have w403624 : H.totalDegree = G.totalDegree := (E G).1
  have w691000 : w061632 H ≤ 2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000) :=
    (E G).2.2.1.trans (Nat.mul_le_mul w875819 (Nat.pow_le_pow_right (by omega) w779249))
  have w152520 : aeval w005195 H = 0 := by rw [w107972]; exact hGξ
  have w883164 : aeval w005195 ((⇑(pderiv w271445))^[H.totalDegree] H) ≠ 0 := by
    obtain ⟨⟨-, hc⟩, hd⟩ := w684366 hlead H.totalDegree le_rfl
    rw [Nat.sub_self] at hd
    rw [hd, Finsupp.single_zero] at hc
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, aeval_C]
    simpa using hc
  have hex : ∃ k, aeval w005195 ((⇑(pderiv w271445))^[k] H) ≠ 0 := ⟨_, w883164⟩
  have w176528 := Nat.find_spec hex
  have w745562 : Nat.find hex ≤ H.totalDegree := Nat.find_min' hex w883164
  have w913015 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at w176528
    exact w176528 w152520
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have w967363 : ¬ (aeval w005195 ((⇑(pderiv w271445))^[k] H) ≠ 0) := Nat.find_min hex (by omega)
  push_neg at w967363
  rw [hk, Function.iterate_succ_apply'] at w176528
  obtain ⟨w862522, hdk⟩ := w684366 hlead k (by omega)
  have w293060 : w061632 ((⇑(pderiv w271445))^[k] H) ≤ 2 ^ (δ ^ 50000) := by
    refine ((w709372 w271445 H k).1.trans ?_).trans (w280173 δ hδ)
    refine Nat.mul_le_mul ?_ w691000
    exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 10 → MvPolynomial (Fin 10) ℤ,
      m' = fun j => if j = w271445 then (⇑(pderiv w271445))^[k] H else bind₁ (w381272 w271445 c) (m j) :=
    ⟨_, rfl⟩
  have w227465 : m' w271445 = (⇑(pderiv w271445))^[k] H := by rw [hm']; simp
  have w329179 : ∀ j, j ≠ w271445 → m' j = bind₁ (w381272 w271445 c) (m j) := by
    intro j hj
    rw [hm']
    simp [hj]
  have hlt : ∀ j : Fin 10, z ≤ j.val → j ≠ w271445 → w271445 < j ∧ z + 1 ≤ j.val := by
    intro j hj w713276
    have : j.val ≠ z := fun h => w713276 (Fin.ext (h.trans hj0.symm))
    exact ⟨by rw [Fin.lt_def]; omega, by omega⟩
  have w649866 : δ ≤ δ ^ 50000 := Nat.le_self_pow (by norm_num) δ
  have w438916 : δ ^ 20000 ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : 2 ^ (δ ^ 50000) ≤ 2 ^ ((δ ^ 50000) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
  have hmn : ∀ j : Fin 10, z ≤ j.val → w061632 (m' j) ≤ 2 ^ (δ ^ 50000) := by
    intro j hj
    by_cases w713276 : j = w271445
    · rw [w713276, w227465]
      exact w293060
    · rw [w329179 j w713276]
      obtain ⟨-, hdj, -⟩ := w631905 j (hlt j hj w713276).2
      refine ((E (m j)).2.2.1.trans ?_).trans (w139305 δ hδ)
      exact Nat.mul_le_mul (hm j (hlt j hj w713276).2) (Nat.pow_le_pow_right (by omega) hdj)
  have hln : ∀ i, w061632 (bind₁ (w381272 w271445 c) (lam i)) ≤ 2 ^ (δ ^ 50000) ∧
      w061632 (bind₁ mu (w028712 w271445 c i)) ≤ 2 ^ (δ ^ 50000) := by
    intro i
    constructor
    · refine ((E (lam i)).2.2.1.trans ?_).trans (w125208 δ hδ)
      refine Nat.mul_le_mul (hl i).1 ?_
      exact (Nat.pow_le_pow_right (by omega) (hlh i).1.totalDegree_le).trans (pow_one _).le
    · have e1 : (w028712 w271445 c i).totalDegree = 1 := by
        have h := (E (X i)).2.1
        rwa [bind₁_X_right, totalDegree_X] at h
      have e2 : w061632 (w028712 w271445 c i) ≤ δ ^ 20000 + 1 + 1 := by
        have h := (E (X i)).2.2.2.1
        rwa [bind₁_X_right, totalDegree_X, w117332, one_mul, pow_one] at h
      have hsub := (w836432 (Fin 10) (Fin 10) (w028712 w271445 c i) mu).1 (2 ^ δ)
        Nat.one_le_two_pow (fun k => (hl k).2)
      rw [e1, pow_one] at hsub
      refine (hsub.trans ?_).trans (w125208 δ hδ)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul le_rfl e2
  refine ⟨w005195, fun i => bind₁ (w381272 w271445 c) (lam i), fun i => bind₁ mu (w028712 w271445 c i), m', ?_,
    hmn, hln⟩
  unfold w960950 w568816 w279396
  refine ⟨by omega, ⟨fun i => ⟨w034791 _ _ (hlh i).1 (w398039 w271445 c), (hln i).1.trans hsq⟩,
    fun i => ⟨w034791 _ _ (w074683 w271445 c i) (fun k => (w371883 k).1), (hln i).2.trans hsq⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ (w381272 w271445 c) (lam k)) (mu k')) = w381272 w271445 c := by
      funext k'
      rw [← bind₁_bind₁, hlm k', bind₁_X_right]
    rw [e]
    have e2 := (E (X i)).2.2.2.2.1
    rwa [bind₁_X_right] at e2
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ mu (w028712 w271445 c k)) (w381272 w271445 c k')) = mu := by
      funext k'
      have e2 := (E (X k')).2.2.2.2.2.1
      rw [bind₁_X_right] at e2
      rw [← bind₁_bind₁, e2, bind₁_X_right]
    rw [e, hml i]
  · intro i
    rw [w107972]
    exact hx i
  · intro j hj
    refine ⟨?_, ?_, (hmn j hj).trans hsq⟩
    · by_cases w713276 : j = w271445
      · rw [w713276, w227465]
        exact ⟨w862522, by omega⟩
      · rw [w329179 j w713276]
        obtain ⟨⟨hL, hpos⟩, -, -⟩ := w631905 j (hlt j hj w713276).2
        exact ⟨((E (m j)).2.2.2.2.2.2 j (hlt j hj w713276).1).1 hL, by rw [(E (m j)).1]; exact hpos⟩
    · by_cases w713276 : j = w271445
      · rw [w713276, w227465, hdk]
        omega
      · rw [w329179 j w713276, (E (m j)).1]
        exact (w631905 j (hlt j hj w713276).2).2.1.trans w649866
  · intro j hj
    by_cases w713276 : j = w271445
    · rw [w713276, w227465]
      exact ⟨w967363, w176528⟩
    · rw [w329179 j w713276, ((E (m j)).2.2.2.2.2.2 j (hlt j hj w713276).1).2, w107972, w107972]
      exact w307406 j (hlt j hj w713276).2

theorem v478784 (w984677 : w138863) (h1b : w316281) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (K : ℕ) (hK : 1024 ≤ K) :
    ∀ z : ℕ, z ≤ 10 → ∀ δ : ℕ, K ≤ δ → δ ≤ K ^ (50000 ^ (10 - z)) →
      ∀ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        w960950 x z δ ξ lam mu m → (∀ j : Fin 10, z ≤ j.val → w061632 (m j) ≤ 2 ^ δ) →
        (∀ i, w061632 (lam i) ≤ 2 ^ δ ∧ w061632 (mu i) ≤ 2 ^ δ) →
        ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
          ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
            w960950 x z δ ξ lam mu m ∧ w597018 z δ ξ ∧
              (∀ j : Fin 10, z ≤ j.val → w061632 (m j) ≤ 2 ^ δ) ∧
              ∀ i, w061632 (lam i) ≤ 2 ^ δ ∧ w061632 (mu i) ≤ 2 ^ δ := by
  intro z
  induction z with
  | zero =>
    intro _ δ w750954 hδ ξ lam mu m hS hm hl
    rw [Nat.sub_zero] at hδ
    exact ⟨0, δ, w750954, hδ, ξ, lam, mu, m, hS, w008763 δ ξ, hm, hl⟩
  | succ z ih =>
    intro hz δ w750954 hδ ξ lam mu m hS hm hl
    by_cases hg : w597018 (z + 1) δ ξ
    · exact ⟨z + 1, δ, w750954, hδ.trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by norm_num) (by omega))), ξ, lam, mu, m, hS, hg, hm, hl⟩
    · obtain ⟨w005195, w952561, mu', m', hS', hm', hl'⟩ :=
        v791119 w984677 h1b x z δ hz (hK.trans w750954) ξ lam mu m hS hm hl hg
      refine ih (by omega) (δ ^ 50000) (w750954.trans (Nat.le_self_pow (by norm_num) δ)) ?_
        w005195 w952561 mu' m' hS' hm' hl'
      have e : 10 - z = 10 - (z + 1) + 1 := by omega
      calc δ ^ 50000 ≤ (K ^ (50000 ^ (10 - (z + 1)))) ^ 50000 := Nat.pow_le_pow_left hδ _
        _ = K ^ (50000 ^ (10 - z)) := by
          rw [e, pow_succ (50000 : ℕ) (10 - (z + 1)), pow_mul]

end w062303

open MvPolynomial w733392.G

theorem w534399 (w984677 : w138863) (h1b : w316281) : v297605 := by
  intro F _ _ x K hK
  have hsq : 1 ≤ 2 ^ (K ^ 2) := Nat.one_le_two_pow
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  refine w062303.v478784 w984677 h1b x K hK 10 le_rfl K le_rfl ?_ x (fun i => X i) (fun i => X i)
    (fun _ => 0) ?_ ?_ ?_
  · rw [Nat.sub_self, pow_zero, pow_one]
  · unfold w960950 w568816 w279396
    refine ⟨le_rfl, ⟨fun i => ⟨isHomogeneous_X ℤ i, ?_⟩, fun i => ⟨isHomogeneous_X ℤ i, ?_⟩,
      fun i => bind₁_X_right _ _, fun i => bind₁_X_right _ _⟩, fun i => aeval_X _ _,
      fun j hj => absurd hj (by have := j.isLt; omega),
      fun j hj => absurd hj (by have := j.isLt; omega)⟩
    · rw [w062303.w117332]; exact hsq
    · rw [w062303.w117332]; exact hsq
  · intro j hj
    exact absurd hj (by have := j.isLt; omega)
  · intro i
    rw [w062303.w117332]
    exact ⟨hK1, hK1⟩

end w733392.E

import P.M77875

section

noncomputable section
namespace w403962.w759676.w393822
open MvPolynomial

def w381272 {s : ℕ} (e : Fin s → ℕ) (P : w222586 (s + 1)) : Polynomial (w222586 s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
    Fin (s + 1) → w222586 (s + 1)) P)

def w474792 {s : ℕ} (e : Fin s → ℕ) : w222586 (s + 1) →+* Polynomial (w222586 s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
      Fin (s + 1) → w222586 (s + 1))).toRingHom

theorem w227581 {s : ℕ} (e : Fin s → ℕ) (P : w222586 (s + 1)) : w474792 e P = w381272 e P :=
  rfl

theorem w427776 {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  rw [finSuccEquiv_apply, eval₂Hom_C]
  rfl

theorem w680900 {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : w381272 e (C c) = Polynomial.C (C c) := by
  rw [w381272, aeval_C, MvPolynomial.algebraMap_eq, w427776]

theorem w171882 {s : ℕ} (e : Fin s → ℕ) : w381272 e (X 0) = Polynomial.X := by
  rw [w381272, aeval_X, Fin.cases_zero, finSuccEquiv_X_zero]

theorem w104983 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    w381272 e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [w381272, aeval_X, Fin.cases_succ, map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero,
    w427776]

theorem w343668 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (w381272 e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [w171882]
    exact Polynomial.natDegree_X_le
  · rw [w104983, add_comm]
    exact Polynomial.natDegree_linear_le

theorem w741534 {s : ℕ} (e : Fin s → ℕ) : (w381272 e (X 0)).coeff 1 = 1 := by
  rw [w171882, Polynomial.coeff_X_one]

theorem w152466 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (w381272 e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  simp [w104983]

theorem w347928 {s : ℕ} (e : Fin s → ℕ) (H : w222586 (s + 1)) :
    w381272 e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, w381272 e (X j) ^ a j := by
  rw [← w227581]
  conv_lhs => rw [H.as_sum]
  simp only [map_sum, monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    map_prod, map_pow]
  simp only [w227581, w680900]

theorem w721564 {R ι : Type} [CommRing R] (S : Finset ι)
    (g : ι → Polynomial R) (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    simpa using congrArg (· * _) (Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j))

theorem w901395 {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (w381272 e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  simp [Fin.prod_univ_succ, w741534, w152466]

theorem w024033 {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  simp [Finsupp.sum_fintype, Fin.sum_univ_succ, Finsupp.tail_apply]

def w740543 {s : ℕ} (H : w222586 (s + 1)) : w222586 s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree),
    monomial (Finsupp.tail a) (H.coeff a)

theorem w752137 {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  simp [eval_monomial, Finsupp.prod_fintype, Finsupp.tail_apply]

theorem w306754 {s : ℕ} (e : Fin s → ℕ) (H : w222586 (s + 1)) :
    (w381272 e H).natDegree ≤ H.totalDegree ∧
      (w381272 e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (w740543 H)) := by
  classical
  have key (a : Fin (s + 1) →₀ ℕ) : (∏ j, w381272 e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, w381272 e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := by
    obtain ⟨h1, h2⟩ := w721564 Finset.univ (fun j => w381272 e (X j)) a
      (w343668 e)
    exact ⟨h1, h2.trans (w901395 e a)⟩
  have hsum (a : Fin (s + 1) →₀ ℕ) : (a.sum fun _ k => k) = ∑ j, a j :=
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle (a) (ha : a ∈ H.support) : ∑ j, a j ≤ H.totalDegree :=
    (hsum a).symm.le.trans (le_totalDegree ha)
  rw [w347928]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finsetSum_coeff, w740543, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, w752137, map_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key a).1.trans_lt
      ((hle a ha).lt_of_ne (by rwa [hsum a] at h))), mul_zero]

theorem w822182 {s : ℕ} (H : w222586 (s + 1)) :
    (w740543 H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (w652168 _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := w024033 a
  omega

theorem w327744 {s : ℕ} (H : w222586 (s + 1)) (hH : H ≠ 0) : w740543 H ≠ 0 := by
  classical
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support (support_nonempty.2 hH)
    fun a => a.sum fun _ k => k
  have hcoeff : (w740543 H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [w740543, coeff_sum, Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [coeff_monomial, ite_eq_right_iff]
      intro ht
      have h1 := w024033 b
      have h2 := w024033 a₀
      have hb' := (Finset.mem_filter.1 hb).2
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by rw [totalDegree] at hb'; omega
      exact (hba (by rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht])).elim
    · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hsup.symm⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem w616809 {s : ℕ} (H : w222586 (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧
    (w381272 e H).leadingCoeff = C h₀ := by
  classical
  set D := H.totalDegree
  obtain ⟨x, hxS, w713276⟩ : ∃ x : Fin s → ℤ,
      (∀ i, x i ∈ (Finset.range (D + 1)).image fun k : ℕ => (k : ℤ)) ∧
        eval x (w740543 H) ≠ 0 := by
    by_contra! hcon
    refine w327744 H hH (eq_zero_of_eval_zero_at_prod_finset _ _ (fun i => ?_) hcon)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree _ i).trans (w822182 H)
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  obtain rfl : x = fun i => (k i : ℤ) := funext fun i => (hkx i).symm
  obtain ⟨h1, h2⟩ := w306754 k H
  have hc : (w381272 k H).coeff D ≠ 0 := by
    rw [h2]
    exact fun h => w713276 (C_injective (Fin s) ℤ (by rw [h, map_zero]))
  refine ⟨k, _, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), w713276, ?_⟩
  rw [Polynomial.leadingCoeff, le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc), h2]

theorem w850528 {s : ℕ} (e : Fin s → ℕ) (P : w222586 (s + 1)) (t : Fin (s + 1) → ℚ) :
    (w381272 e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom
      (t 0)).comp (w474792 e) = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [w227581, w171882]
    · simp [w227581, w104983]
  exact RingHom.congr_fun h P

theorem w018706 {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem w820253 {X b s : ℕ} {f : w222586 (s + 1)} (hf : v721114 X b f) (k : ℕ) :
    v721114 X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · simp [h]
    · exact (Nat.le_add_right _ _).trans
        ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) :=
      fun m m' h => by simpa using congrArg Finsupp.tail h
    calc w526300 ((finSuccEquiv ℤ s f).coeff k)
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩,
            (f.coeff m).natAbs := by
          simp [w526300, Finset.sum_map, finSuccEquiv_coeff_coeff]
      _ ≤ w526300 f := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rwa [mem_support_iff, finSuccEquiv_coeff_coeff, ← mem_support_iff] at hm'

theorem w475224 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j :
      w222586 (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (totalDegree_X _).le
  · refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (w652168 _ _).trans (by simp)

theorem w661330 {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b)
    (j : Fin (s + 1)) :
    v721114 X (b + 1) (Fin.cases (MvPolynomial.X 0)
      (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j : w222586 (s + 1)) := by
  refine ⟨(w475224 e j).trans (by omega), ?_⟩
  have w462571 := w526343 hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · change w403962.w526300 (MvPolynomial.X 0 : w222586 (s + 1)) ≤ _
    rw [w403962.w669383]
    omega
  · simp only [Fin.cases_succ]
    refine (w403962.w187810 _ _).trans ?_
    rw [w403962.w669383, C_mul_X_eq_monomial, w403962.w289370, Int.natAbs_natCast]
    have := he i
    omega

theorem w485583 (hSC : w689631) {X b s : ℕ} (e : Fin s → ℕ) (P : w222586 (s + 1))
    (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (hP : v721114 X b P) :
    w901085 X (b + b * (b + 1)) (w381272 e P) ∧ (w381272 e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP
    (w661330 e hX he)
  have w795580 : (w381272 e P).natDegree ≤ b := by
    rw [w381272, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((w018706 _ (w475224 e) P).trans hP.1)
  exact ⟨⟨w795580.trans (Nat.le_add_right _ _), w820253 hsub⟩, w795580⟩

end w403962.w759676.w393822

module
public import P.M05035
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355.v633830
open MvPolynomial

def w381272 {s : ℕ} (e : Fin s → ℕ) (P : w222586 (s + 1)) : Polynomial (w222586 s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → w222586 (s + 1)) P)

def w474792 {s : ℕ} (e : Fin s → ℕ) : w222586 (s + 1) →+* Polynomial (w222586 s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → w222586 (s + 1))).toRingHom

theorem w227581 {s : ℕ} (e : Fin s → ℕ) (P : w222586 (s + 1)) : w474792 e P = w381272 e P := rfl

theorem w427776 {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  have h := (finSuccEquiv ℤ s).commutes c
  rw [MvPolynomial.algebraMap_eq] at h
  exact h.trans (congrArg (fun f : ℤ →+* Polynomial (w222586 s) => f c)
    (RingHom.ext_int _ (Polynomial.C.comp (C : ℤ →+* w222586 s))))

theorem w680900 {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : w381272 e (C c) = Polynomial.C (C c) := by
  rw [w381272, aeval_C, MvPolynomial.algebraMap_eq, w427776]

theorem w171882 {s : ℕ} (e : Fin s → ℕ) : w381272 e (X 0) = Polynomial.X := by
  rw [w381272, aeval_X]
  simp only [Fin.cases_zero, finSuccEquiv_X_zero]

theorem w104983 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    w381272 e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [w381272, aeval_X]
  simp only [Fin.cases_succ]
  rw [map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero, w427776]

theorem w343668 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) : (w381272 e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [w171882]
    exact Polynomial.natDegree_X_le
  · rw [w104983, add_comm]
    exact Polynomial.natDegree_linear_le

theorem w741534 {s : ℕ} (e : Fin s → ℕ) : (w381272 e (X 0)).coeff 1 = 1 := by
  rw [w171882, Polynomial.coeff_X_one]

theorem w152466 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (w381272 e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  rw [w104983, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  simp

theorem w347928 {s : ℕ} (e : Fin s → ℕ) (H : w222586 (s + 1)) :
    w381272 e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, w381272 e (X j) ^ a j := by
  rw [← w227581]
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod]
  simp only [map_pow, w227581, w680900]

theorem w721564 {R ι : Type} [CommRing R] (S : Finset ι) (g : ι → Polynomial R)
    (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro j S hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j)

theorem w901395 {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (w381272 e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  rw [Fin.prod_univ_succ, w741534, one_pow, one_mul, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [w152466, map_pow]

theorem w024033 {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ]
  simp only [Finsupp.tail_apply]

def w740543 {s : ℕ} (H : w222586 (s + 1)) : w222586 s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree), monomial (Finsupp.tail a) (H.coeff a)

theorem w752137 {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [Finsupp.tail_apply]

theorem w306754 {s : ℕ} (e : Fin s → ℕ) (H : w222586 (s + 1)) :
    (w381272 e H).natDegree ≤ H.totalDegree ∧
      (w381272 e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (w740543 H)) := by
  classical
  have key : ∀ a : Fin (s + 1) →₀ ℕ, (∏ j, w381272 e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, w381272 e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := fun a => by
    obtain ⟨h1, h2⟩ := w721564 Finset.univ (fun j => w381272 e (X j)) a
      (w343668 e)
    exact ⟨h1, h2.trans (w901395 e a)⟩
  have hsum : ∀ a : Fin (s + 1) →₀ ℕ, (a.sum fun _ k => k) = ∑ j, a j := fun a =>
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle : ∀ a ∈ H.support, ∑ j, a j ≤ H.totalDegree := fun a ha => (hsum a).symm.le.trans (le_totalDegree ha)
  rw [w347928]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finset_sum_coeff, w740543]
  simp only [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, w752137, map_mul]
  · have hlt : (∏ j, w381272 e (X j) ^ a j).natDegree < H.totalDegree :=
      (key a).1.trans_lt (lt_of_le_of_ne (hle a ha) (by rwa [hsum a] at h))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

theorem w822182 {s : ℕ} (H : w222586 (s + 1)) :
    (w740543 H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (w652168 _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := w024033 a
  omega

theorem w327744 {s : ℕ} (H : w222586 (s + 1)) (hH : H ≠ 0) : w740543 H ≠ 0 := by
  classical
  have w713276 : H.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hH (support_eq_empty.1 h)
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support w713276 fun a => a.sum fun _ k => k
  have hD : (a₀.sum fun _ k => k) = H.totalDegree := hsup.symm
  have hcoeff : (w740543 H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [w740543, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [if_neg]
      intro ht
      apply hba
      have hb' := (Finset.mem_filter.1 hb).2
      have h1 := w024033 b
      have h2 := w024033 a₀
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by omega
      rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨ha₀, hD⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem w616809 {s : ℕ} (H : w222586 (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧ (w381272 e H).leadingCoeff = C h₀ := by
  classical
  have hE := w327744 H hH
  have w795580 : ∀ i, (w740543 H).degreeOf i ≤ H.totalDegree := fun i =>
    (degreeOf_le_totalDegree _ i).trans (w822182 H)
  have hx : ∃ x : Fin s → ℤ, (∀ i, x i ∈ (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ)) ∧
      eval x (w740543 H) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hE (eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ))
      (fun i => by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Nat.lt_succ_of_le (w795580 i)) hcon)
  obtain ⟨x, hxS, w713276⟩ := hx
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  have hxk : x = fun i => ((k i : ℕ) : ℤ) := funext fun i => (hkx i).symm
  rw [hxk] at w713276
  refine ⟨k, eval (fun i => (k i : ℤ)) (w740543 H),
    fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), w713276, ?_⟩
  obtain ⟨h1, h2⟩ := w306754 k H
  have hc : (w381272 k H).coeff H.totalDegree ≠ 0 := by
    rw [h2]
    intro h
    exact w713276 (MvPolynomial.C_injective (Fin s) ℤ (by rw [h, map_zero]))
  have hnd : (w381272 k H).natDegree = H.totalDegree := le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc)
  rw [Polynomial.leadingCoeff, hnd, h2]

theorem w850528 {s : ℕ} (e : Fin s → ℕ) (P : w222586 (s + 1)) (t : Fin (s + 1) → ℚ) :
    (w381272 e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0)).comp (w474792 e) =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · simp [w227581, w680900]
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [w227581, w171882]
      · simp [w227581, w104983]
  exact RingHom.congr_fun h P

theorem w018706 {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem w820253 {X b s : ℕ} {f : w222586 (s + 1)} (hf : v721114 X b f) (k : ℕ) :
    v721114 X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold w526300
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem w669383 {σ : Type} (i : σ) : w526300 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, w289370]
  rfl

theorem w475224 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j : w222586 (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    exact (totalDegree_X _).le
  · simp only [Fin.cases_succ]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (w652168 _ _).trans (by simp)

theorem w661330 {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (j : Fin (s + 1)) :
    v721114 X (b + 1) (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j :
      w222586 (s + 1)) := by
  refine ⟨(w475224 e j).trans (by omega), ?_⟩
  have w462571 := w526343 hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    rw [w669383]
    omega
  · simp only [Fin.cases_succ]
    refine (w187810 _ _).trans ?_
    rw [w669383, C_mul_X_eq_monomial, w289370, Int.natAbs_natCast]
    have := he i
    omega

theorem w485583 (hSC : w689631) {X b s : ℕ} (e : Fin s → ℕ) (P : w222586 (s + 1)) (hX : 2 ≤ X)
    (he : ∀ i, e i ≤ b) (hP : v721114 X b P) :
    w901085 X (b + b * (b + 1)) (w381272 e P) ∧ (w381272 e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP (w661330 e hX he)
  have w795580 : (w381272 e P).natDegree ≤ b := by
    rw [w381272, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((w018706 _ (w475224 e) P).trans hP.1)
  exact ⟨⟨w795580.trans (Nat.le_add_right _ _), fun k => w820253 hsub k⟩, w795580⟩

end w439130.w966260.w930355.v633830

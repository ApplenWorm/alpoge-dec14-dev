import P.M73091
import P.M41964

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial _root_.NumberField _root_.w351061 w439130.V.w618655 Module Height

private lemma w143758 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  have w619250 : (fun k => algebraMap F L (![x, 1] k)) = ![algebraMap F L x, 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (algebraMap F L x) = mulHeight₁ x ^ finrank F L := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← w619250,
      w560503.w659254]
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow]

private lemma w517541 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w204204 : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have w795580 : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (finrank_mul_finrank ℚ F L).symm
  unfold ht
  rw [w143758, w795580]
  field_simp

private lemma w467624 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w425786 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, logHeight₁_zero]

private lemma w763487 {B : ℕ} : ∀ {n : ℕ} (d d' : Fin n → ℕ), (∀ j, d j < B) →
    (∀ j, d' j < B) → ∑ j, d j * B ^ (j : ℕ) = ∑ j, d' j * B ^ (j : ℕ) → d = d'
  | 0, _, _, _, _, _ => funext fun j => j.elim0
  | n + 1, d, d', hd, hd', hs => by
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have split : ∀ e : Fin (n + 1) → ℕ, ∑ j, e j * B ^ (j : ℕ) = e 0 + B * ∑ j : Fin n,
        e j.succ * B ^ (j : ℕ) := by
      intro e
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [split, split] at hs
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % B) hs
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0),
          Nat.mod_eq_of_lt (hd' 0)] at this
      exact this
    have hS := Nat.eq_of_mul_eq_mul_left hB (by omega : B * ∑ j : Fin n, d j.succ * B ^ (j : ℕ) =
      B * ∑ j : Fin n, d' j.succ * B ^ (j : ℕ))
    have ih := w763487 (fun j => d j.succ) (fun j => d' j.succ) (fun j => hd _)
        (fun j => hd' _) hS
    funext j
    exact Fin.cases h0 (fun j => congrFun ih j) j

private lemma w039945 {B : ℕ} : ∀ {n : ℕ} (d : Fin n → ℕ), (∀ j, d j < B) → ∑ j,
    d j * B ^ (j : ℕ) < B ^ n
  | 0, _, _ => by simp
  | n + 1, d, hd => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have e1 : ∑ j : Fin n, d j.succ * (B * B ^ (j : ℕ)) = B * ∑ j : Fin n,
        d j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    have ih := Nat.mul_le_mul_left B (Nat.succ_le_of_lt
        (w039945 (fun j => d j.succ) (fun j => hd _)))
    have := hd 0
    rw [Nat.mul_succ] at ih
    omega

section Substitution

variable {F ι : Type} [Field F] [Fintype ι]

private def w755291 (g : ℕ) (m : ι →₀ ℕ) : ℕ := ∑ i, m i * (g + 1) ^ (Fintype.equivFin ι i : ℕ)

private def w190780 (g : ℕ) : MvPolynomial ι F →ₐ[F] Polynomial F :=
  aeval fun i => Polynomial.X ^ ((g + 1) ^ (Fintype.equivFin ι i : ℕ))

private lemma w641028 (g : ℕ) (m : ι →₀ ℕ) (c : F) :
    w190780 g (monomial m c) = Polynomial.C c * Polynomial.X ^ w755291 g m := by
  rw [w190780, aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, w755291]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma w896187 (g : ℕ) (Q : MvPolynomial ι F) (k : ℕ) :
    (w190780 g Q).coeff k = ∑ m ∈ Q.support, if k = w755291 g m then Q.coeff m else 0 := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => by rw [w641028, Polynomial.coeff_C_mul_X_pow]

private lemma w387828 (g : ℕ) (m : ι →₀ ℕ) :
    w755291 g m = ∑ j, m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ) := by
  have := Equiv.sum_comp (Fintype.equivFin ι) fun j =>
      m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ)
  simp only [Equiv.symm_apply_apply] at this
  exact this

private lemma w648424 (g : ℕ) {m m' : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) (hm' : ∀ i, m' i ≤ g)
    (h : w755291 g m = w755291 g m') : m = m' := by
  rw [w387828, w387828] at h
  have hd := w763487 _ _ (fun j => Nat.lt_succ_of_le (hm _))
      (fun j => Nat.lt_succ_of_le (hm' _)) h
  ext i
  simpa using congrFun hd (Fintype.equivFin ι i)

private lemma w207061 (g : ℕ) {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) :
    w755291 g m < (g + 1) ^ Fintype.card ι := by
  rw [w387828]
  exact w039945 _ fun j => Nat.lt_succ_of_le (hm _)

omit [Fintype ι] in
private lemma w988879 {Q : MvPolynomial ι F} {g : ℕ} (hQ : Q.totalDegree ≤ g) :
    ∀ m ∈ Q.support, ∀ i, m i ≤ g :=
  fun _ hm i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree Q i).trans hQ)

private lemma w395561 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    {m : ι →₀ ℕ} (hm : m ∈ Q.support) : (w190780 g Q).coeff (w755291 g m) = Q.coeff m := by
  rw [w896187, Finset.sum_eq_single m]
  · simp
  · intro m' hm' w713276
    rw [ite_eq_right_iff]
    intro h
    exact absurd (w648424 g (hQ m' hm') (hQ m hm) h.symm) w713276
  · intro h
    exact absurd hm h

private lemma w387019 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    (k : ℕ) :
    (w190780 g Q).coeff k = 0 ∨ ∃ m ∈ Q.support, k = w755291 g m ∧ (w190780 g Q).coeff k = Q.coeff m := by
  by_cases h : ∃ m ∈ Q.support, k = w755291 g m
  · obtain ⟨m, hm, rfl⟩ := h
    exact Or.inr ⟨m, hm, rfl, w395561 g hQ hm⟩
  · left
    rw [w896187]
    exact Finset.sum_eq_zero fun m hm => ite_eq_right_iff.mpr fun hk => absurd ⟨m, hm, hk⟩ h

end Substitution

private def w252984 (D : ℕ) : Polynomial (MvPolynomial (Fin (D + 1)) ℤ) :=
  ∑ k : Fin (D + 1), Polynomial.monomial (k : ℕ) (X k)

private lemma w536548 (D j : ℕ) :
    (w252984 D).coeff j = if h : j < D + 1 then X ⟨j, h⟩ else 0 := by
  rw [w252984, Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro hkj
      exact absurd (Fin.ext hkj) hk
    · simp
  · exact Finset.sum_eq_zero fun k _ => by
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro hkj
      have := k.isLt
      omega

private lemma w721313 {σ : Type} {D : ℕ} (hD : 1 ≤ D) (k : σ) :
    v992012 D (X k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hD, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private lemma w339678 {D : ℕ} (hD : 1 ≤ D) : w596923 D (w252984 D) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun j => ?_⟩
  · rw [w536548]
    split_ifs
    · omega
    · rfl
  · rw [w536548]
    split_ifs
    · exact w721313 hD _
    · exact ⟨by simp, by simp⟩

private lemma w560716 {G : ℕ → ℕ} (hR : w439130.V.w618655.w805659.w210951 G) {D : ℕ} (hD : 1 ≤ D) {L
    : Type}
    [Field L]
    [NumberField L] (q : Polynomial L) (hq : q ≠ 0) (w795580 : q.natDegree ≤ D) {x : L}
        (hx : q.IsRoot x) :
    ht x ≤ G D * (1 + ∑ k : Fin (D + 1), ht (q.coeff k)) := by
  refine hR D L (Fin (D + 1)) (fun k => q.coeff k) x (w252984 D)
      (w339678 hD) ?_ ?_
  · refine ⟨q.natDegree, ?_⟩
    rw [w536548]
    split_ifs
    · rw [aeval_X]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq
    · omega
  · rw [w252984, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Fin.sum_univ_eq_sum_range (fun k => q.coeff k * x ^ k),
        ← Polynomial.eval_eq_sum_range' (by omega)]
    exact hx

private lemma w379076 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Int.natAbs_add_le _ _

private lemma w117407 {σ α : Type} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ t ∈ s, f t).support, ((∑ t ∈ s, f t).coeff a).natAbs ≤
      ∑ t ∈ s, ∑ a ∈ (f t).support, ((f t).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (w379076 _ _).trans (Nat.add_le_add_left ih _)

private lemma w827866 (σ : Type) [Fintype σ] (j : ℕ) :
    (esymm σ ℤ j).IsHomogeneous j := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  simpa [(Finset.mem_powersetCard.mp hs).2] using
    IsHomogeneous.prod s (fun i => (X i : MvPolynomial σ ℤ)) (fun _ => 1) fun i _ =>
        isHomogeneous_X ℤ i

private lemma w344091 {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    v992012 D (esymm σ ℤ j) := by
  classical
  refine ⟨(w827866 σ j).totalDegree_le.trans hj, ?_⟩
  rw [esymm_eq_sum_monomial]
  refine (w117407 _ _).trans ?_
  calc _ ≤ ∑ _t ∈ Finset.powersetCard j (Finset.univ : Finset σ), 1 :=
        Finset.sum_le_sum fun t _ => by simp [support_monomial]
    _ = (Fintype.card σ).choose j := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ 2 ^ Fintype.card σ := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hσ

private lemma w421680 {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    v992012 D ((-1) ^ j * esymm σ ℤ j) := by
  obtain ⟨h1, h2⟩ := w344091 (j := j) hσ hj
  rcases neg_one_pow_eq_or (MvPolynomial σ ℤ) j with h | h <;> rw [h]
  · rw [one_mul]
    exact ⟨h1, h2⟩
  · rw [neg_one_mul]
    exact ⟨by rwa [totalDegree_neg], by simpa [support_neg, coeff_neg] using h2⟩

private lemma w727066 {L : Type} [Field L] {c b a x : L} (h1 : 1 = c * b)
    (hx : x = c * a) :
    b ≠ 0 ∧ b * x = a := by
  refine ⟨fun hb => ?_, ?_⟩
  · rw [hb, mul_zero] at h1
    exact one_ne_zero h1
  · rw [hx, ← mul_assoc, mul_comm b c, ← h1, one_mul]

private lemma w272705 {G : ℕ → ℕ} (hR : w439130.V.w618655.w805659.w210951 G) (hQ :
    w439130.V.w618655.w332159 G) {D : ℕ}
    (hD : 1 ≤ D)
    {F : Type} [Field F] [NumberField F] (p w : Polynomial F) {h : ℝ} (hp : p ≠ 0)
    (w795580 : p.natDegree ≤ D)
    (hh : ∀ k, ht (p.coeff k) ≤ h) (hwp : w ∣ p) {k₀ : ℕ} (hk₀ : w.coeff k₀ = 1) (k : ℕ) :
    ht (w.coeff k) ≤ G D * (1 + D * (G D * (1 + (D + 1) * h))) := by
  classical
  have : CharZero p.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap F p.SplittingField).injective
  have : FiniteDimensional ℚ p.SplittingField := Module.Finite.trans F p.SplittingField
  have : NumberField p.SplittingField := ⟨⟩
  have h0 : 0 ≤ h := (w467624 _).trans (hh 0)
  have w378007 : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have w963865 : (0 : ℝ) ≤ G D * (1 + (D + 1) * h) := by positivity
  have hpL : p.map (algebraMap F p.SplittingField) ≠ 0 := Polynomial.map_ne_zero hp
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hk₀
  have w037815 : w.map (algebraMap F p.SplittingField) ∣ p.map (algebraMap F p.SplittingField) :=
    Polynomial.map_dvd _ hwp
  have hsplit : (w.map (algebraMap F p.SplittingField)).Splits :=
    (Polynomial.SplittingField.splits p).of_dvd hpL w037815
  have w432456 : ∀ x ∈ (p.map (algebraMap F p.SplittingField)).roots, ht x ≤
      G D * (1 + (D + 1) * h) := by
    intro x hx
    have w244574 : (p.map (algebraMap F p.SplittingField)).natDegree ≤ D := by
      rw [Polynomial.natDegree_map]
      exact w795580
    refine (w560716 hR hD _ hpL w244574 ((Polynomial.mem_roots hpL).mp hx)).trans ?_
    gcongr
    calc ∑ k : Fin (D + 1), ht ((p.map (algebraMap F p.SplittingField)).coeff k) ≤ ∑ _k :
          Fin (D + 1), h :=
          Finset.sum_le_sum fun k _ => by
            rw [Polynomial.coeff_map, w517541]
            exact hh k
      _ = (D + 1) * h := by simp
  have w682920 : w.natDegree ≤ D := (Polynomial.natDegree_le_of_dvd hwp hp).trans w795580
  by_cases hk : k ≤ w.natDegree
  swap
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), w425786]
    positivity
  have w260551 : k₀ ≤ w.natDegree := by
    by_contra hc
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hk₀
    exact zero_ne_one hk₀
  have w083233 : (w.map (algebraMap F p.SplittingField)).natDegree = w.natDegree :=
      Polynomial.natDegree_map _
  have hcard : (w.map (algebraMap F p.SplittingField)).roots.card =
      (w.map (algebraMap F p.SplittingField)).natDegree := hsplit.natDegree_eq_card_roots.symm
  set l := (w.map (algebraMap F p.SplittingField)).roots.toList with hl
  have w573381 : Finset.univ.val.map l.get = (w.map (algebraMap F p.SplittingField)).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : l.length = w.natDegree := by
    rw [hl, Multiset.length_toList, hcard, w083233]
  have hcoeff : ∀ j ≤ w.natDegree, algebraMap F p.SplittingField (w.coeff j) =
      (w.map (algebraMap F p.SplittingField)).leadingCoeff *
        aeval l.get ((-1) ^ (w.natDegree - j) * esymm (Fin l.length) ℤ (w.natDegree - j)) := by
    intro j hj
    rw [← Polynomial.coeff_map, Polynomial.coeff_eq_esymm_roots_of_card hcard (by rwa [w083233]), w083233,
        map_mul,
      map_pow, map_neg, map_one, aeval_esymm_eq_multiset_esymm, w573381, mul_assoc]
  have hσ : Fintype.card (Fin l.length) ≤ D := by
    rw [Fintype.card_fin, hlen]
    exact w682920
  have hquot : w913216 D l.get (algebraMap F p.SplittingField (w.coeff k)) := by
    have h1 := hcoeff k₀ w260551
    rw [hk₀, map_one] at h1
    refine ⟨(-1) ^ (w.natDegree - k) * esymm (Fin l.length) ℤ (w.natDegree - k),
      (-1) ^ (w.natDegree - k₀) * esymm (Fin l.length) ℤ (w.natDegree - k₀),
      w421680 hσ (by omega), w421680 hσ (by omega), ?_, ?_⟩
    · exact (w727066 h1 (hcoeff k hk)).1
    · exact (w727066 h1 (hcoeff k hk)).2
  have hsum : ∑ i, ht (l.get i) ≤ D * (G D * (1 + (D + 1) * h)) := by
    calc ∑ i, ht (l.get i) ≤ ∑ _i : Fin l.length, (G D * (1 + (D + 1) * h) : ℝ) :=
          Finset.sum_le_sum fun i _ => w432456 _
            (Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpL w037815)
                (Multiset.mem_toList.mp (List.get_mem _ _)))
      _ = l.length * (G D * (1 + (D + 1) * h)) := by simp
      _ ≤ D * (G D * (1 + (D + 1) * h)) := by
          gcongr
          rw [hlen]
          exact_mod_cast w682920
  rw [← w517541 F p.SplittingField]
  refine (hQ D p.SplittingField (Fin l.length) l.get _ hquot).trans ?_
  gcongr

private lemma w694893 {a : ℕ} {G G' : ℕ → ℕ} (hs : v155653 a G G') {g D : ℕ} (hD : D ≤ w522146 a g) :
    G D * (1 + D * (D + 1) * G D) ≤ G' g := by
  obtain ⟨⟨hmono, w350180⟩, w004267⟩ := hs
  have w759487 : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (w350180 b)
  have w453135 : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (w759487 _)
  have w215061 : D ≤ G (G g) := hD.trans ((w350180 g).trans (w759487 _))
  have w378007 : G D ≤ G (G g) := hmono (hD.trans (w350180 g))
  have w724196 : G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) ≤ (G (G g) + 2) ^ 4 := by
    have : (G (G g) + 2) ^ 4 = G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) +
        (7 * G (G g) ^ 3 + 24 * G (G g) ^ 2 + 31 * G (G g) + 16) := by ring
    rw [this]
    exact Nat.le_add_right _ _
  have hfy : (G (G g) + 2) ^ 4 ≤ w522146 a (G (G g)) := by
    unfold w522146
    calc (G (G g) + 2) ^ 4 ≤ (a + G (G g) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + G (G g) + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (show 2 ≤ a + 10 by omega) 2))
  calc G D * (1 + D * (D + 1) * G D) ≤ G (G g) *
        (1 + G (G g) * (G (G g) + 1) * G (G g)) := by gcongr
    _ ≤ G (G (G g)) := w724196.trans (hfy.trans (w350180 _))
    _ = G^[3] g := rfl
    _ ≤ G^[9] g := by
        rw [show 9 = 6 + 3 from rfl, Function.iterate_add_apply]
        exact w453135 6 _
    _ ≤ G' g := w004267 g

private lemma w182802 {a : ℕ} {G G' : ℕ → ℕ} (hs : v155653 a G G') {g D : ℕ}
    (hD : D ≤ w522146 a g) {h : ℝ}
    (hh : 0 ≤ h) : (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤ G' g * (1 + h) := by
  have hn : ((G D * (1 + D * (D + 1) * G D) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast w694893 hs hD
  push_cast at hn
  have hG : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have w378662 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤
        (G D : ℝ) * (1 + D * (D + 1) * G D) * (1 + h) := by
        nlinarith [mul_nonneg hG hh, sq_nonneg ((D : ℝ) * G D)]
    _ ≤ G' g * (1 + h) := mul_le_mul_of_nonneg_right hn (by linarith)

private lemma w418388 (a g : ℕ) : (g + 1) ^ (2 * a + 1) ≤ w522146 a g := by
  unfold w522146
  calc (g + 1) ^ (2 * a + 1) ≤ (a + g + 2) ^ (2 * a + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem w302298 : w770590 := by
  intro a G G' w424931 hR hQ g F ι _ _ _ P W h hι hP w795580 w639332 w325611 w313712 α
  classical
  obtain ⟨α₀, hα₀⟩ := w313712
  have hD : 1 ≤ (g + 1) ^ (2 * a + 1) := Nat.one_le_pow _ _ (Nat.succ_pos g)
  have w547309 : W ≠ 0 := by
    rintro rfl
    simp at hα₀
  have w000035 : W.totalDegree ≤ g := by
    obtain ⟨V, hV⟩ := w325611
    have hV0 : V ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hV
      exact hP hV
    rw [hV, totalDegree_mul_of_isDomain w547309 hV0] at w795580
    omega
  have hPb := w988879 w795580
  have w703229 := w988879 w000035
  have w354342 : ∀ m : ι →₀ ℕ, (∀ i, m i ≤ g) → w755291 g m < (g + 1) ^ (2 * a + 1) := fun m hm =>
    (w207061 g hm).trans_le (Nat.pow_le_pow_right (Nat.succ_pos g) hι)
  have hp : w190780 (F := F) g P ≠ 0 := by
    obtain ⟨m, hm⟩ : ∃ m, m ∈ P.support := by
      by_contra hc
      push Not at hc
      exact hP (MvPolynomial.ext _ _ fun m => by simpa using hc m)
    intro h0
    have := w395561 g hPb hm
    rw [h0, Polynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this.symm
  have hpdeg : (w190780 (F := F) g P).natDegree ≤ (g + 1) ^ (2 * a + 1) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rcases w387019 g hPb N with h0 | ⟨m, hm, rfl, _⟩
    · exact h0
    · exact absurd hN (not_lt.mpr (w354342 m (hPb m hm)).le)
  have w767044 : 0 ≤ h := (w467624 _).trans (w639332 0)
  have hph : ∀ k, ht ((w190780 (F := F) g P).coeff k) ≤ h := fun k => by
    rcases w387019 g hPb k with h0 | ⟨m, _, _, he⟩
    · rw [h0, w425786]
      exact w767044
    · rw [he]
      exact w639332 m
  have w956863 : α₀ ∈ W.support := MvPolynomial.mem_support_iff.mpr (by rw [hα₀]; exact one_ne_zero)
  have hk₀ : (w190780 (F := F) g W).coeff (w755291 g α₀) = 1 := by
    rw [w395561 g w703229 w956863, hα₀]
  have key := w272705 hR hQ hD _ _ hp hpdeg hph (map_dvd (w190780 g) w325611) hk₀
  have hnum := w182802 w424931 (w418388 a g) w767044
  by_cases hα : α ∈ W.support
  · rw [← w395561 g w703229 hα]
    exact (key _).trans (by exact_mod_cast hnum)
  · rw [MvPolynomial.notMem_support_iff.mp hα, w425786]
    positivity

end w403962.w820376.w057328

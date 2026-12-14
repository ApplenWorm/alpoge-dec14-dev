import P.M62238

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893
open w439130.w966260.v542217 (w007973)

section w363142
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]

private def w724118 (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : v174850 dep) : ℕ :=
  Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) a

private def w415130 (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    v129527 K dep →ₐ[K] Polynomial (v129527 K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)

private def v452367 (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    w300491 p ν (v129527 K fun _ : ν ⊕ ν => m + 1) :=
  fun i => w317477 p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + w317477 p (fun _ : ν ⊕ ν => m + 1) K (.inr i)

private def w502063 (m : ℕ) (K σ ν : Type) [Field K] :
    (v129527 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] v129527 (v129527 K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩

omit [Fact p.Prime] in
private theorem w615456 [Fact p.Prime] {κ : Type} (a : v174850 fun _ : κ => m + 1) :
    v957260 p 1 a * (p : ℝ) ^ m = w724118 p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_apply, w724118, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have w573381 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [w269440, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp

private theorem w188697 {κ : Type} {t k : ℕ} {M : v129527 K fun _ : κ => m + 1}
    (hM : M ∈ w360719 p (fun _ : κ => m + 1) K 1 t ⊓ w271546 p (fun _ : κ => m + 1) K 1 k)
    {a : v174850 fun _ : κ => m + 1} (ha : a ∈ M.support) :
    t * p ^ m ≤ w724118 p _ a ∧ w724118 p _ a ≤ k * p ^ m := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h1 : (t : ℝ) ≤ v957260 p 1 a := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).1) ha
  have h2 : v957260 p 1 a ≤ k := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).2) ha
  have e := w615456 (p := p) a
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [e] at this
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [e] at this
    exact_mod_cast this

private theorem w146536 {κ : Type} {k : ℕ} {a : v174850 fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ w724118 p _ a) (h2 : w724118 p _ a ≤ k * p ^ m) :
    monomial a c ∈ w360719 p (fun _ : κ => m + 1) K 1 1 ⊓ w271546 p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := w615456 (p := p) a
  have w860464 : (1 : ℝ) * (p : ℝ) ^ m ≤ v957260 p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : v957260 p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right w860464 hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos

omit [Fact p.Prime] in
private theorem w489880 {κ : Type} {dep : κ → ℕ} (b : v174850 dep) (c : K) :
    w415130 p K dep (monomial b c) =
      Polynomial.monomial (w724118 p dep b) (monomial b c) := by
  classical
  rw [w415130, aeval_monomial, monomial_eq, w724118, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem w212045 {κ : Type} {dep : κ → ℕ} (P : v129527 K dep) (e : ℕ)
    (a : v174850 dep) :
    ((w415130 p K dep P).coeff e).coeff a = if w724118 p dep a = e then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [w489880, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : w724118 p dep b = e <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem w767356 {κ : Type} (dep : κ → ℕ) (l : κ) :
    WittVector.map (w415130 p K dep).toRingHom (w317477 p dep K l) =
      WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (w317477 p dep K l) := by
  ext n
  rw [w548559.w704070, WittVector.map_coeff, WittVector.map_coeff]
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w415130]
    erw [aeval_X]
  · simp

private theorem w880458 {κ : Type} (dep : κ → ℕ) (l l' : κ) (j : ℕ) :
    IsWeightedHomogeneous (fun v : v973332 dep => p ^ v.1.2)
      ((w317477 p dep K l + w317477 p dep K l').coeff j) (p ^ j) := by
  intro b hb
  have key : w415130 p K dep ((w317477 p dep K l + w317477 p dep K l').coeff j) =
      Polynomial.monomial (p ^ j) ((w317477 p dep K l + w317477 p dep K l').coeff j) := by
    have h := WittVector.map_coeff (w415130 p K dep).toRingHom (w317477 p dep K l + w317477 p dep K l') j
    rw [map_add, w767356, w767356, ← mul_add, ← map_add,
      w548559.w704070, WittVector.map_coeff] at h
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact h.symm
  have h := w212045 (p := p) ((w317477 p dep K l + w317477 p dep K l').coeff j)
    (w724118 p dep b) b
  rw [key, Polynomial.coeff_monomial, if_pos rfl] at h
  by_contra w713276
  rw [if_neg fun h' => w713276 (h'.symm)] at h
  exact hb (by simpa using h.symm)

private theorem w781132 {ν : Type} (a : v174850 fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : v973332 fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (v452367 p m K ν) (monomial a c)) (w724118 p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, w724118, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (w880458 _ _ _ _).pow _

private theorem w132499 {ν : Type} {M : w007973 K (m + 1) ν}
    {b : v174850 fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (v452367 p m K ν) M).support) :
    ∃ a ∈ M.support, w724118 p _ b = w724118 p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, w781132 a _ w713276⟩

private theorem w292022 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : v174850 fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : v174850 fun _ : σ ⊕ ν => m + 1) (a : v174850 fun _ : ν => m + 1),
      w502063 m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      w724118 p _ b = w724118 p _ a + ∑ i, w731930 p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [w724118, w731930]⟩ ?_
  rintro ⟨⟨i | i, j⟩, w573381⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), w573381⟩ n + a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, w502063]
      erw [aeval_X]
      dsimp only
      rw [← map_pow, C_mul_monomial]
      erw [← monomial_single_add]
    · simp only [w724118, map_add] at hw ⊢
      rw [hw]
      erw [Finsupp.weight_single, Finsupp.weight_single]
      simp only [smul_eq_mul]
      ring
  · refine ⟨Finsupp.single ⟨(.inr i, j), w573381⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, w502063]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [w724118, w731930, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : v973332 (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), w573381⟩ n) =
          if i = i' then n * p ^ j else 0 := by
        intro i'
        erw [Finsupp.weight_single]
        by_cases h' : i = i'
        · subst h'; simp
        · simp [h']
      erw [Finsupp.weight_single, Finset.sum_congr rfl fun i' _ => hs i', Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      simp only [smul_eq_mul]
      ring

private theorem w204803 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : v174850 fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : v174850 fun _ : σ ⊕ ν => m + 1) (a : v174850 fun _ : ν => m + 1),
      w502063 m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      w724118 p _ b = w724118 p _ a + ∑ i, w731930 p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := w292022 (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : v129527 K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem w916550 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : w007973 K (m + 1) ν}
    (hM : M ∈ w360719 p (fun _ : ν => m + 1) K 1 t ⊓ w271546 p (fun _ : ν => m + 1) K 1 k)
    (I : v174850 fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, w731930 p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (w502063 m K σ ν (ev K _ (v452367 p m K ν) M)).coeff I ∈
      w360719 p (fun _ : ν => m + 1) K 1 1 ⊓ w271546 p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (v452367 p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := w204803 (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with w743437
  · subst w743437
    obtain ⟨a', ha', hwa⟩ := w132499 (p := p) hb
    obtain ⟨h1, h2⟩ := w188697 hM ha'
    have e1 : w724118 p _ a + ∑ i, w731930 p I' (Sum.inr i) = w724118 p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, w731930 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact w146536 _ (by omega) (by omega)
  · exact Submodule.zero_mem _

private theorem w452463 {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have w722735 : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, w722735])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

end w363142

theorem w040463 : w512360 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (v129527 K fun _ : ν ⊕ ν => m + 1) →ₐ[K] v129527 S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (w502063 m K σ ν) with hχ
  have w990265 : ∀ v : v973332 fun _ : ν => m + 1,
      χ ((v452367 p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((v452367 p m K ν i).coeff j) =
      (WittVector.map C (r i) + w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((v452367 p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (v452367 p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, v452367, map_add]
    refine w452463 j (fun j' w112884 => ?_) (fun j' w112884 => ?_)
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff, WittVector.map_coeff]
      simp only [w317477, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, w502063]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply, map_C, ev]
      erw [aeval_X]
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff]
      simp only [w317477, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, w502063]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply]
      erw [map_X]
  have key : ev K (fun _ : ν => m + 1)
      (fun i => WittVector.map C (r i) + w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M =
      χ (ev K (fun _ : ν => m + 1) (v452367 p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext w990265]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (w916550 hM I hI)

end w439130.w078010

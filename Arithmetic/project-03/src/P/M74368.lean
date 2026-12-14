module
public import P.M13879

@[expose] public section

noncomputable section

namespace w439130.w611278

open Polynomial NumberField Module
open scoped TensorProduct

variable {L : Type} [Field L] [NumberField L]

private theorem w999948 {θ : 𝓞 L}
    (h : (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0) :
    IntermediateField.adjoin ℚ {(θ : L)} = ⊤ := by
  set H := (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup
  have hsub : ∀ z ∈ Algebra.adjoin ℤ {θ},
      ((z : 𝓞 L) : L) ∈ IntermediateField.adjoin ℚ {(θ : L)} := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.mem_adjoin_simple_self ℚ _
    | algebraMap r => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | mul x y _ _ hx hy => simpa using mul_mem hx hy
  have hint : ∀ y : 𝓞 L, (y : L) ∈ IntermediateField.adjoin ℚ {(θ : L)} := by
    intro y
    have hmem : H.index • y ∈ Algebra.adjoin ℤ {θ} := H.nsmul_index_mem y
    have hm : (H.index : L) ≠ 0 := by exact_mod_cast h
    have e : (y : L) = (H.index : L)⁻¹ * ((H.index • y : 𝓞 L) : L) := by
      rw [nsmul_eq_mul]
      push_cast
      field_simp
    rw [e]
    exact mul_mem (inv_mem (natCast_mem _ _)) (hsub _ hmem)
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  exact div_mem (hint a) (hint b)

def w984562 {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 L)) : MvPolynomial (Fin n) ℤ :=
  Matrix.det (Matrix.of fun i j : Fin n =>
    Matrix.mulVec ((∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) ℤ) •
      (Algebra.leftMulMatrix b (b k)).map (MvPolynomial.C (σ := Fin n))) ^ (j : ℕ))
      (fun l => MvPolynomial.C (b.repr 1 l)) i)

omit [NumberField L] in
private theorem w013437 {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 L)) (c : Fin n → ℤ) :
    MvPolynomial.eval c (w984562 b) = b.det (fun j : Fin n => (∑ k, c k • b k) ^ (j : ℕ)) := by
  have hG : (MvPolynomial.eval c).mapMatrix (∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) ℤ) •
      (Algebra.leftMulMatrix b (b k)).map (MvPolynomial.C (σ := Fin n))) =
      Algebra.leftMulMatrix b (∑ k, c k • b k) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul]
    ext i j
    simp [Matrix.smul_apply]
  rw [w984562, RingHom.map_det, Basis.det_apply]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Basis.toMatrix_apply,
    RingHom.map_mulVec, ← RingHom.mapMatrix_apply, map_pow, hG, ← map_pow,
    show (⇑(MvPolynomial.eval c) ∘ fun l => MvPolynomial.C (b.repr 1 l)) = ⇑(b.repr 1) from
      funext fun l => MvPolynomial.eval_C _, Algebra.leftMulMatrix_mulVec_repr, mul_one]

theorem w021566 {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 L))
    (c : Fin n → ℤ) :
    (Algebra.adjoin ℤ {∑ k, c k • b k}).toSubmodule.toAddSubgroup.index =
      (MvPolynomial.eval c (w984562 b)).natAbs := by
  rw [w013437]
  set x : 𝓞 L := ∑ k, c k • b k
  have hint : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral x
  have hn : finrank ℚ L = n := by
    rw [← RingOfIntegers.rank, finrank_eq_card_basis b, Fintype.card_fin]
  have w396330 : (minpoly ℚ (x : L)).natDegree = (minpoly ℤ x).natDegree := by
    rw [show (x : L) = algebraMap (𝓞 L) L x from rfl,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ L hint]
    exact (minpoly.monic hint).natDegree_map _
  have w795580 : (minpoly ℤ x).natDegree ≤ n := by
    rw [← w396330, ← hn]
    exact minpoly.natDegree_le _
  rcases lt_or_eq_of_le w795580 with hlt | heq
  · have w557112 : b.det (fun j : Fin n => x ^ (j : ℕ)) = 0 := by
      refine b.det.map_linearDependent _ fun hli => ?_
      have hsum : ∑ j : Fin n, (minpoly ℤ x).coeff j • x ^ (j : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (minpoly ℤ x).coeff j • x ^ j) n,
          ← aeval_eq_sum_range' hlt, minpoly.aeval]
      have h0 := linearIndependent_iff'.mp hli Finset.univ (fun j => (minpoly ℤ x).coeff j) hsum
        ⟨_, hlt⟩ (Finset.mem_univ _)
      have h1 : (minpoly ℤ x).coeff (minpoly ℤ x).natDegree = 1 := (minpoly.monic hint).leadingCoeff
      simp only at h0
      rw [h1] at h0
      exact one_ne_zero h0
    rw [w557112, Int.natAbs_zero]
    by_contra h
    have htop := w999948 h
    have w061138 : IsIntegral ℚ (x : L) := Algebra.IsIntegral.isIntegral _
    have hfin := IntermediateField.adjoin.finrank w061138
    rw [htop, IntermediateField.finrank_top', hn, w396330] at hfin
    omega
  · set N : Submodule ℤ (𝓞 L) := (Algebra.adjoin ℤ {x}).toSubmodule
    let bN : Basis (Fin n) ℤ N :=
      ((Algebra.adjoin.powerBasis' hint).basis.map
        (Subalgebra.toSubmoduleEquiv _).symm).reindex (finCongr heq)
    have hb := Submodule.natAbs_det_basis_change b N bN
    have hcoe : ((↑) ∘ bN : Fin n → 𝓞 L) = fun j : Fin n => x ^ (j : ℕ) := by
      funext j
      simp only [bN, Function.comp_apply, Basis.reindex_apply, Basis.map_apply,
        PowerBasis.coe_basis, Algebra.adjoin.powerBasis'_gen]
      change ((⟨x, _⟩ : Algebra.adjoin ℤ {x}) ^ ((finCongr heq).symm j : ℕ) : 𝓞 L) = _
      simp
    rw [hcoe] at hb
    change Submodule.cardQuot N = _
    rw [Submodule.cardQuot_apply, ← hb]

private theorem w618781 {n : ℕ} (M : Fin n → Matrix (Fin n) (Fin n) ℤ)
    (i l : Fin n) :
    ((∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) ℤ) •
      (M k).map (MvPolynomial.C (σ := Fin n))) i l).IsHomogeneous 1 := by
  rw [Matrix.sum_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  simpa using (MvPolynomial.isHomogeneous_X ℤ k).mul (MvPolynomial.isHomogeneous_C _ (M k i l))

private theorem w746889 {n : ℕ}
    (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ)) (hG : ∀ i l, (G i l).IsHomogeneous 1)
    (v : Fin n → ℤ) (j : ℕ) (i : Fin n) :
    (Matrix.mulVec (G ^ j) (fun l => MvPolynomial.C (v l)) i).IsHomogeneous j := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    exact MvPolynomial.isHomogeneous_C _ _
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec, dotProduct]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => ?_
    rw [add_comm]
    exact (hG i l).mul (ih l)

omit [NumberField L] in
theorem w908994 {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 L)) :
    (w984562 b).IsHomogeneous (n * (n - 1) / 2) := by
  have hcol : ∀ i j : Fin n, (Matrix.mulVec ((∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) ℤ) •
      (Algebra.leftMulMatrix b (b k)).map (MvPolynomial.C (σ := Fin n))) ^ (j : ℕ))
      (fun l => MvPolynomial.C (b.repr 1 l)) i).IsHomogeneous j := fun i j =>
    w746889 _ (w618781 _) _ _ _
  have hsum : ∑ i : Fin n, (i : ℕ) = n * (n - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]
  rw [w984562, Matrix.det_apply', ← hsum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have w728137 := MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun i : Fin n => (i : ℕ))
    fun i _ => hcol (σ i) i
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) ((Equiv.Perm.sign σ : ℤ))).mul w728137

omit [NumberField L] in
theorem w726913 {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 L)) :
    (w984562 b).totalDegree ≤ n * (n - 1) / 2 := by
  by_cases h : w984562 b = 0
  · rw [h, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · exact ((w908994 b).totalDegree h).le

private theorem w965583 (D : ℕ) :
    ∀ (g : ℤ[X]) (M : ℤ), g.natDegree ≤ D → (∀ i ≤ D, M ∣ g.eval (i : ℤ)) →
      ∀ j, M ∣ (D.factorial : ℤ) * g.coeff j := by
  induction D with
  | zero =>
    intro g M hg hM j
    have w822889 : g = C (g.coeff 0) := eq_C_of_natDegree_le_zero hg
    have h0 := hM 0 le_rfl
    rw [w822889, eval_C] at h0
    rw [w822889, coeff_C]
    split_ifs
    · simpa using h0
    · simp
  | succ D ih =>
    intro g M hg hM j
    have hsum : M ∣ (fwdDiff 1)^[D + 1] g.eval 0 := by
      rw [fwdDiff_iter_eq_sum_shift]
      refine Finset.dvd_sum fun k hk => ?_
      rw [zsmul_eq_mul]
      refine Dvd.dvd.mul_left ?_ _
      have hk' : k ≤ D + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simpa using hM k hk'
    have ha : M ∣ ((D + 1).factorial : ℤ) * g.coeff (D + 1) := by
      rcases lt_or_eq_of_le hg with hlt | heq
      · rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
        exact dvd_zero M
      · have hfd := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial g) 0
        rw [heq] at hfd
        rw [hfd] at hsum
        simpa [Polynomial.leadingCoeff, heq, mul_comm] using hsum
    set P : ℤ[X] := descPochhammer ℤ (D + 1) with hP
    have hPdeg : P.natDegree = D + 1 := descPochhammer_natDegree _ _
    have w815787 : P.Monic := monic_descPochhammer ℤ (D + 1)
    set h : ℤ[X] := g - C (g.coeff (D + 1)) * P with hh
    have w768426 : h.natDegree ≤ D := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hh, coeff_sub, coeff_C_mul]
      rcases Nat.lt_or_ge (D + 1) N with hlt | hle
      · rw [coeff_eq_zero_of_natDegree_lt (p := g) (lt_of_le_of_lt hg hlt),
          coeff_eq_zero_of_natDegree_lt (p := P) (by rw [hPdeg]; exact hlt)]
        simp
      · have hN' : N = D + 1 := by omega
        subst hN'
        have := w815787.coeff_natDegree
        rw [hPdeg] at this
        rw [this, mul_one, sub_self]
    have w240610 : ∀ i ≤ D, M ∣ h.eval (i : ℤ) := by
      intro i hi
      have hPi : P.eval (i : ℤ) = 0 := by
        rw [hP, descPochhammer_eval_eq_descFactorial]
        exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hh, eval_sub, eval_mul, eval_C, hPi, mul_zero, sub_zero]
      exact hM i (by omega)
    have hj := ih h M w768426 w240610 j
    have e : ((D + 1).factorial : ℤ) * g.coeff j = ((D : ℤ) + 1) * ((D.factorial : ℤ) * h.coeff j) +
        (((D + 1).factorial : ℤ) * g.coeff (D + 1)) * P.coeff j := by
      rw [hh, coeff_sub, coeff_C_mul, Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_left ha _)

private theorem w602259 {q D K : ℕ} (hq : q.Prime) {g : ℤ[X]}
    (hg : g.natDegree ≤ D) (hc : ∃ j, ¬ (q : ℤ) ^ (K + 1) ∣ g.coeff j) :
    ∃ t : ℤ, ¬ (q : ℤ) ^ (K + padicValNat q D.factorial + 1) ∣ g.eval t := by
  have := Fact.mk hq
  by_contra w264725
  simp only [not_exists, not_not] at w264725
  obtain ⟨j, hj⟩ := hc
  apply hj
  have hd := w965583 D g _ hg (fun i _ => w264725 i) j
  set v := padicValNat q D.factorial with w573381
  obtain ⟨u, hu⟩ : q ^ v ∣ D.factorial := pow_padicValNat_dvd
  have w396826 : ¬ q ∣ u := by
    intro w157548
    apply pow_succ_padicValNat_not_dvd (p := q) (Nat.factorial_ne_zero D)
    rw [← w573381, pow_succ]
    calc q ^ v * q ∣ q ^ v * u := Nat.mul_dvd_mul_left _ w157548
      _ = D.factorial := hu.symm
  have hd' : (q : ℤ) ^ v * (q : ℤ) ^ (K + 1) ∣ (q : ℤ) ^ v * ((u : ℤ) * g.coeff j) := by
    have e1 : (q : ℤ) ^ v * (q : ℤ) ^ (K + 1) = (q : ℤ) ^ (K + v + 1) := by ring
    have e2 : (q : ℤ) ^ v * ((u : ℤ) * g.coeff j) = (D.factorial : ℤ) * g.coeff j := by
      rw [hu]
      push_cast
      ring
    rw [e1, e2]
    exact hd
  have w836134 := (mul_dvd_mul_iff_left (pow_ne_zero v (by exact_mod_cast hq.ne_zero))).mp hd'
  have hcop : IsCoprime ((q : ℤ) ^ (K + 1)) (u : ℤ) := by
    have : Nat.Coprime (q ^ (K + 1)) u :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr w396826)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  exact hcop.dvd_of_dvd_mul_left w836134

private theorem w562426 {q D : ℕ} (hq : q.Prime) :
    ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (K : ℕ), F.totalDegree ≤ D →
      (∃ m, ¬ (q : ℤ) ^ (K + 1) ∣ F.coeff m) →
      ∃ c : Fin n → ℤ,
        ¬ (q : ℤ) ^ (K + n * padicValNat q D.factorial + 1) ∣ MvPolynomial.eval c F := by
  intro n
  induction n with
  | zero =>
    intro F K _ hm
    obtain ⟨m, hm⟩ := hm
    refine ⟨Fin.elim0, ?_⟩
    have hm0 : m = 0 := Subsingleton.elim _ _
    rw [MvPolynomial.eq_C_of_isEmpty F, MvPolynomial.eval_C]
    simpa [hm0] using hm
  | succ n ih =>
    intro F K hF hm
    obtain ⟨m, hm⟩ := hm
    set P := MvPolynomial.finSuccEquiv ℤ n F with w799076
    have hcoeff : (P.coeff (m 0)).coeff (Finsupp.tail m) = F.coeff m := by
      rw [w799076, MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    have w713276 : P.coeff (m 0) ≠ 0 := by
      intro h0
      apply hm
      rw [← hcoeff, h0]
      simp
    have w795580 : (P.coeff (m 0)).totalDegree ≤ D :=
      le_trans (le_trans (Nat.le_add_right _ _)
        (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F (m 0) w713276)) hF
    obtain ⟨c', hc'⟩ := ih (P.coeff (m 0)) K w795580 ⟨Finsupp.tail m, by rwa [hcoeff]⟩
    set g : Polynomial ℤ := Polynomial.map (MvPolynomial.eval c') P with hg
    have w192123 : g.natDegree ≤ D := by
      refine le_trans Polynomial.natDegree_map_le ?_
      rw [w799076, MvPolynomial.natDegree_finSuccEquiv]
      exact le_trans (MvPolynomial.degreeOf_le_totalDegree F 0) hF
    obtain ⟨t, ht⟩ := w602259 (K := K + n * padicValNat q D.factorial) hq
      w192123 ⟨m 0, by rw [hg, Polynomial.coeff_map]; exact hc'⟩
    refine ⟨Fin.cons t c', ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval', ← w799076, ← hg]
    have e : K + (n + 1) * padicValNat q D.factorial + 1 =
        K + n * padicValNat q D.factorial + padicValNat q D.factorial + 1 := by ring
    rw [e]
    exact ht

theorem w134678 {n D q : ℕ} (hq : q.Prime)
    {F : MvPolynomial (Fin n) ℤ} (hF : F.totalDegree ≤ D)
    (hF0 : MvPolynomial.map (Int.castRingHom (ZMod q)) F ≠ 0) :
    ∃ c : Fin n → ℤ, MvPolynomial.eval c F ≠ 0 ∧
      padicValNat q (MvPolynomial.eval c F).natAbs ≤ n * padicValNat q D.factorial := by
  have := Fact.mk hq
  have hm : ∃ m, ¬ (q : ℤ) ^ (0 + 1) ∣ F.coeff m := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hF0
    refine ⟨m, fun hd => hm ?_⟩
    rw [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hd
  obtain ⟨c, hc⟩ := w562426 hq n F 0 hF hm
  rw [zero_add] at hc
  have w713276 : MvPolynomial.eval c F ≠ 0 := fun h0 => hc (h0 ▸ dvd_zero _)
  refine ⟨c, w713276, ?_⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  apply hc
  have hdvd : q ^ (n * padicValNat q D.factorial + 1) ∣ (MvPolynomial.eval c F).natAbs :=
    (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr w713276)).mpr hlt
  have := Int.natCast_dvd.mpr hdvd
  exact_mod_cast this

omit [NumberField L] in
theorem w362045 {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 L)) (K : Type) [CommRing K]
    (c : Fin n → K) :
    MvPolynomial.eval c (MvPolynomial.map (Int.castRingHom K) (w984562 b)) =
      (Algebra.TensorProduct.basis K b).det
        (fun j : Fin n => (∑ k, c k • (Algebra.TensorProduct.basis K b) k) ^ (j : ℕ)) := by
  set w809348 := Algebra.TensorProduct.basis K b with hBt
  set φ : MvPolynomial (Fin n) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) c with hφ
  have w063781 : ∀ p, MvPolynomial.eval c (MvPolynomial.map (Int.castRingHom K) p) = φ p := by
    intro p
    rw [hφ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_map]
  have hG : φ.mapMatrix (∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) ℤ) •
      (Algebra.leftMulMatrix b (b k)).map (MvPolynomial.C (σ := Fin n))) =
      Algebra.leftMulMatrix w809348 (∑ k, c k • w809348 k) := by
    ext i l
    rw [map_sum, Matrix.sum_apply, Algebra.leftMulMatrix_eq_repr_mul, Finset.sum_mul, map_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, smul_mul_assoc, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    congr 1
    · simp [hφ]
    · rw [hBt, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.basis_repr_tmul,
        one_smul, Finsupp.mapRange_apply, Algebra.leftMulMatrix_eq_repr_mul]
      simp [hφ]
  have w573381 : (⇑φ ∘ fun l => MvPolynomial.C (b.repr 1 l)) = ⇑(w809348.repr 1) := by
    funext l
    rw [Function.comp_apply, hφ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      show (1 : K ⊗[ℤ] 𝓞 L) = 1 ⊗ₜ 1 from rfl, hBt, Algebra.TensorProduct.basis_repr_tmul,
      one_smul, Finsupp.mapRange_apply]
    rfl
  rw [w063781, w984562, RingHom.map_det, Basis.det_apply]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Basis.toMatrix_apply,
    RingHom.map_mulVec, ← RingHom.mapMatrix_apply, map_pow, hG, w573381,
    ← map_pow, Algebra.leftMulMatrix_mulVec_repr, mul_one]

end w439130.w611278

module

public import P.M63656
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Algebra.Polynomial.Identities

@[expose] public section

noncomputable section

namespace w387988.w897473

open Polynomial

private theorem w376243 {E : Type*} [Field E] (P : (PowerSeries E)[X])
    (a : PowerSeries E) :
    PowerSeries.constantCoeff (P.eval a) =
      (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff a) := by
  rw [eval_map, eval₂_hom]

private theorem w323475 {A : Type*} [CommRing A] (P : A[X]) (d a : A)
    (h : ∀ i, d ∣ P.coeff i) : d ∣ P.eval a := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _

private theorem w945276 {E A : Type*} [Field E] [CharZero E] [CommRing A] (φ : E →+* A)
    (n e e' : ℕ) (he : e ∈ Finset.range (n + 1)) (w681963 : e' ∈ Finset.range (n + 1)) :
    ((Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ).eval (φ (e' : E)) =
      if e = e' then 1 else 0 := by
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [eval_map, eval₂_hom]
  split_ifs with h
  · subst h
    rw [Lagrange.eval_basis_self hinj he, map_one]
  · rw [Lagrange.eval_basis_of_ne h w681963, map_zero]

private theorem w493884 {E A : Type*} [Field E] [CharZero E] [CommRing A] [IsDomain A]
    (φ : E →+* A) (n : ℕ) (Q : A[X]) (hQ : Q.natDegree ≤ n) :
    Q = ∑ e ∈ Finset.range (n + 1), C (Q.eval (φ (e : E))) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ := by
  classical
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    ((Finset.range (n + 1)).image fun e : ℕ => φ (e : E)) ?_ ?_
  · intro x hx
    obtain ⟨e', w681963, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_sub, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, w945276 φ n e' e' w681963 w681963]
      simp
    · intro e he w713276
      rw [eval_mul, w945276 φ n e e' he w681963]
      simp [w713276]
    · intro h
      exact absurd w681963 h
  · have hi : Function.Injective fun e : ℕ => φ (e : E) := φ.injective.comp Nat.cast_injective
    rw [Finset.card_image_of_injective _ hi, Finset.card_range]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (Nat.lt_succ_of_le (max_le hQ ?_))
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map, Lagrange.natDegree_basis hinj he, Finset.card_range, Nat.add_sub_cancel]

private theorem w697409 {E : Type*} [Field E] (P : (PowerSeries E)[X]) (a : PowerSeries E)
    (L N : ℕ) (hL : 0 < L) (hN : P.natDegree ≤ N) (hlead : IsUnit (P.coeff N))
    (ha : PowerSeries.X ^ L ∣ P.eval a) (hd : IsUnit (P.derivative.eval a)) :
    ∃ σ, P.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - a := by
  obtain ⟨w, hw⟩ := hlead
  have w295639 : (C (↑w⁻¹ : PowerSeries E) * P).Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one N ((natDegree_C_mul_le _ _).trans hN) ?_
    rw [coeff_C_mul, ← hw, Units.inv_mul]
  have w430777 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  obtain ⟨σ, hσ, w634888⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (C (↑w⁻¹ : PowerSeries E) * P) w295639 a
    (by
      rw [Ideal.mem_span_singleton, eval_mul, eval_C]
      exact dvd_mul_of_dvd_right (w430777.trans ha) _)
    (by rw [derivative_C_mul, eval_mul, eval_C]; exact ((Units.isUnit _).mul hd).map _)
  have w365465 : P.eval σ = 0 := by
    have h0 := hσ.eq_zero
    rw [eval_mul, eval_C] at h0
    exact (Units.mul_right_eq_zero _).mp h0
  refine ⟨σ, w365465, ?_⟩
  obtain ⟨k, hk⟩ := binomExpansion P σ (a - σ)
  rw [add_sub_cancel, w365465, zero_add] at hk
  have hc : PowerSeries.constantCoeff σ = PowerSeries.constantCoeff a := by
    have h1 := Ideal.mem_span_singleton.mp w634888
    rwa [PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at h1
  have hunit : IsUnit (P.derivative.eval σ + k * (a - σ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff] at hd ⊢
    rwa [map_add, map_mul, map_sub, hc, sub_self, mul_zero, add_zero, w376243, hc,
      ← w376243]
  have hfac : P.eval a = (a - σ) * (P.derivative.eval σ + k * (a - σ)) := by
    rw [hk]
    ring
  rw [hfac] at ha
  rw [← neg_sub, dvd_neg]
  exact hunit.dvd_mul_right.mp ha


private theorem w684607 (E : Type) [Field E] (ι : Type) [Fintype ι]
    (u : ι → PowerSeries E) (D₀ : ℕ) :
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ 0 ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ w027929 W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0 := by
  refine ⟨fun j => PowerSeries.C (PowerSeries.constantCoeff (u j)), fun j => ?_⟩
  refine ⟨by rw [pow_zero]; exact one_dvd _, by simp,
    (X - C (PowerSeries.constantCoeff (u j))).map C, ?_, ⟨?_, fun i => ?_⟩, ?_⟩
  · intro h
    have h1 := congrArg (fun P : E[X][X] => P.coeff 1) h
    simp [coeff_X_one] at h1
  · refine natDegree_map_le.trans ?_
    rw [natDegree_X_sub_C]
    nlinarith
  · rw [coeff_map, natDegree_C]
    exact Nat.zero_le _
  · rw [eval₂_map]
    simp [coeToPowerSeries.ringHom_apply, coe_C]

theorem w127220 : w969075 := by
  intro E _ _ ι _ u D₀ L p r hinj w713276 w399193
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact w684607 E ι u D₀
  set n := Fintype.card ι
  have hsn : ∀ e ∈ Finset.range (n + 1), e ≤ n := fun e he =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have w860654 : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  have w303083 : ∀ e ∈ Finset.range (n + 1),
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).natDegree = n := by
    intro e he
    rw [Lagrange.natDegree_basis w860654 he, Finset.card_range, Nat.add_sub_cancel]
  obtain ⟨w283858, w201026⟩ : ∃ w283858 : ℕ → E[X], w283858 = fun e => ∏ e' ∈ (Finset.range (n + 1)).erase e, r e' :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E[X], R = ∏ e ∈ Finset.range (n + 1), r e := ⟨_, rfl⟩
  have w807056 : ∀ e ∈ Finset.range (n + 1), r e * w283858 e = R := fun e he => by
    rw [w201026, hR, Finset.mul_prod_erase _ _ he]
  have w914978 : ∀ e ∈ Finset.range (n + 1), (w283858 e).natDegree ≤ n * D₀ := by
    intro e he
    rw [w201026]
    refine le_trans (natDegree_prod_le _ _) (le_trans (Finset.sum_le_card_nsmul _ _ D₀ fun e' w681963 =>
      (w399193 e' (hsn e' (Finset.mem_of_mem_erase w681963))).2.2.1) ?_)
    rw [Finset.card_erase_of_mem he, Finset.card_range, smul_eq_mul, Nat.add_sub_cancel]
  obtain ⟨W, hW⟩ : ∃ W : E[X][X], W = ∑ e ∈ Finset.range (n + 1), C (p e * w283858 e) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map C := ⟨_, rfl⟩
  obtain ⟨w654877, w448513⟩ : ∃ w654877 : (PowerSeries E)[X], w654877 = ∑ e ∈ Finset.range (n + 1),
      C ((p e : PowerSeries E) * (w283858 e : PowerSeries E)) *
        (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map PowerSeries.C :=
    ⟨_, rfl⟩
  have hcomp : coeToPowerSeries.ringHom.comp (C : E →+* E[X]) =
      (PowerSeries.C : E →+* PowerSeries E) := by
    ext c
    simp [coeToPowerSeries.ringHom_apply, coe_C]
  have w411008 : W.map coeToPowerSeries.ringHom = w654877 := by
    simp only [hW, w448513, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_map, hcomp,
      map_mul, coeToPowerSeries.ringHom_apply]
  have w364349 : w654877.natDegree ≤ n := by
    rw [w448513]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_map_le.trans (w303083 e he).le
  have w252676 : ∀ e' ∈ Finset.range (n + 1), w654877.eval (PowerSeries.C (e' : E)) =
      (p e' : PowerSeries E) * (w283858 e' : PowerSeries E) := by
    intro e' w681963
    rw [w448513, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, w945276 (PowerSeries.C : E →+* PowerSeries E) n e' e' w681963 w681963]
      simp
    · intro e he w713276
      rw [eval_mul, w945276 (PowerSeries.C : E →+* PowerSeries E) n e e' he w681963]
      simp [w713276]
    · intro h
      exact absurd w681963 h
  obtain ⟨f, hf⟩ : ∃ f : (PowerSeries E)[X], f = Lagrange.nodal Finset.univ u := ⟨_, rfl⟩
  have w547617 : f.natDegree = n := by rw [hf, Lagrange.natDegree_nodal, Finset.card_univ]
  have w044520 : f.coeff n = 1 := by
    rw [← w547617]
    exact hf ▸ Lagrange.nodal_monic
  obtain ⟨w085608, w029106⟩ : ∃ w085608 : PowerSeries E, w085608 = ∏ j, -u j := ⟨_, rfl⟩
  have w862938 : f.eval 0 = w085608 := by
    rw [hf, Lagrange.eval_nodal, w029106]
    simp only [zero_sub]
  have w970528 : PowerSeries.constantCoeff w085608 ≠ 0 := by
    rw [w029106, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [map_neg]
    exact neg_ne_zero.mpr (by simpa using w713276 j 0 (Nat.zero_le _))
  have w647841 : IsUnit w085608 := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr w970528
  have w797648 : PowerSeries.constantCoeff (R : PowerSeries E) = 1 := by
    rw [constantCoeff_coe, hR, coeff_zero_prod]
    exact Finset.prod_eq_one fun e he => (w399193 e (hsn e he)).1
  obtain ⟨D, hD⟩ : ∃ D : (PowerSeries E)[X], D = C w085608 * w654877 - C (R : PowerSeries E) * f :=
    ⟨_, rfl⟩
  have w797783 : D.natDegree ≤ n := by
    rw [hD]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans w364349) ?_)
    exact (natDegree_C_mul_le _ _).trans w547617.le
  have w739702 : ∀ e ∈ Finset.range (n + 1),
      PowerSeries.X ^ L ∣ D.eval (PowerSeries.C (e : E)) := by
    intro e he
    have h1 := (w399193 e (hsn e he)).2.2.2
    have h2 : D.eval (PowerSeries.C (e : E)) = -(w283858 e : PowerSeries E) *
        ((r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) -
          (p e : PowerSeries E) * ∏ j, -u j) := by
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, w252676 e he, hf, Lagrange.eval_nodal,
        map_natCast, ← w807056 e he, Polynomial.coe_mul, ← w029106]
      ring
    rw [h2]
    exact dvd_mul_of_dvd_right h1 _
  have w058356 : ∀ i, PowerSeries.X ^ L ∣ D.coeff i := by
    intro i
    rw [w493884 (PowerSeries.C : E →+* PowerSeries E) n D w797783, finsetSum_coeff]
    exact Finset.dvd_sum fun e he => by
      rw [coeff_C_mul]
      exact dvd_mul_of_dvd_left (w739702 e he) _
  have w430777 : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  have hlead : IsUnit (w654877.coeff n) := by
    have h1 := PowerSeries.X_dvd_iff.mp (w430777.trans (w058356 n))
    rw [hD, coeff_sub, coeff_C_mul, coeff_C_mul, w044520, mul_one, map_sub, map_mul, w797648] at h1
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  have hex : ∀ j, ∃ σ, w654877.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - u j := by
    intro j
    refine w697409 w654877 (u j) L n hL w364349 hlead ?_ ?_
    · have h1 := w323475 D _ (u j) w058356
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hf,
        Lagrange.eval_nodal_at_node (Finset.mem_univ j), mul_zero, sub_zero] at h1
      exact w647841.dvd_mul_left.mp h1
    · have h1 := w323475 (derivative D) _ (u j) fun i => by
        rw [coeff_derivative]
        exact dvd_mul_of_dvd_left (w058356 (i + 1)) _
      have h2 := PowerSeries.X_dvd_iff.mp (w430777.trans h1)
      have hfd : PowerSeries.constantCoeff ((derivative f).eval (u j)) ≠ 0 := by
        rw [hf, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
          Lagrange.eval_nodal, map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        rw [map_sub, sub_ne_zero]
        exact fun h => (Finset.mem_erase.mp hk).1 (hinj h).symm
      rw [hD, derivative_sub, derivative_C_mul, derivative_C_mul, eval_sub, eval_mul, eval_C,
        eval_mul, eval_C, map_sub, map_mul, map_mul, w797648, one_mul, sub_eq_zero] at h2
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0
      rw [h0, mul_zero] at h2
      exact hfd h2.symm
  choose σ hσ using hex
  refine ⟨σ, fun j => ⟨(hσ j).2, ?_, W, ?_, ⟨?_, fun i => ?_⟩, ?_⟩⟩
  · have h1 := PowerSeries.X_dvd_iff.mp (w430777.trans (hσ j).2)
    rwa [map_sub, sub_eq_zero] at h1
  · intro h
    have h1 : w654877 = 0 := by rw [← w411008, h, Polynomial.map_zero]
    rw [h1, coeff_zero] at hlead
    exact not_isUnit_zero hlead
  · rw [hW]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_map_le.trans ((w303083 e he).le.trans ?_)
    nlinarith
  · rw [hW, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    refine natDegree_mul_le.trans ?_
    have h1 := (w399193 e (hsn e he)).2.1
    have h2 := w914978 e he
    nlinarith
  · rw [← eval_map, w411008]
    exact (hσ j).1

end w387988.w897473

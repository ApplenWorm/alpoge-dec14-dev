import P.M92971
import P.M01073
import P.M99008
import P.M14619
import P.M58762
import P.M70710
set_option autoImplicit false
noncomputable section
namespace w930540.w495262
open Polynomial NumberField Height Module IntermediateField
open w744256 (w340002 v154339)
open w456828 (T Le w560616 w718892 w161764)
variable {g : ℕ} {a : w340002}
theorem w095416 : w536022 g a ↔ ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ v596482 p ≤ 2 ^ g ∧ aeval a p = 0 :=
  ⟨fun ⟨H, u, b, c⟩ => by
    obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    exact ⟨p, fun z => u (by rw [z, map_zero]), w917819.1 b.1, w418779.symm.trans_le b.2, (w954094 _).symm.trans c⟩,
  fun ⟨p, u, b, c, d⟩ => ⟨v481252 p, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 u, ⟨w917819.2 b, w418779.trans_le c⟩, (w954094 _).trans d⟩⟩
theorem w324344 (h : v074912 g a) : w536022 (g + 2) a := let ⟨p, u, b, c, d⟩ := h; w095416.2 ⟨p, u, by omega, w463296 b c, d⟩
theorem w361913 (g : ℕ) : ∃ s : Finset w340002, {a | w536022 g a} = ↑s ∧ s.card ≤ T 10 g := by
  classical
  have c := w456828.B.w472507.w074208 Unit g
  have f := Set.finite_of_encard_le_coe c
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_unique] at c
  have t : T 8 (g + 1) ≤ T 9 g := (w456828.w566885 8 ((Nat.add_right_comm _ _ _).trans_le (w456828.w714058 1 _))).trans_eq (w456828.w506559 8 1 _)
  refine ⟨(f.toFinset.biUnion fun H => ((MvPolynomial.uniqueAlgEquiv ℤ Unit H).aroots w340002).toFinset).filter (w536022 g),
    Set.ext fun a => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, h⟩), fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩,
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (w560616 1 9 ((Le.v570375 (c.trans t)).mul (Le.v570375 (w718892 9 le_rfl)))))⟩
  · obtain ⟨p, u, b, c, d⟩ := w095416.1 h
    refine Finset.mem_biUnion.2 ⟨v481252 p, f.mem_toFinset.2 ⟨w917819.2 b, w418779.trans_le c⟩, ?_⟩
    rw [AlgEquiv.apply_symm_apply, Multiset.mem_toFinset, mem_aroots]
    exact ⟨u, d⟩
  · obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    rw [AlgEquiv.apply_symm_apply]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (w917819.1 (f.mem_toFinset.1 m).1)))
theorem v602423 {K : Type} [Field K] [NumberField K] (x : K) (φ : K →+* ℂ) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
      one_le_pow₀ (le_max_right _ _)) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _)))
theorem v037707 {K : Type} [Field K] [NumberField K] {x : K} (r : finrank ℚ K ≤ T 12 g) (h : logHeight₁ x ≤ g * finrank ℚ K) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ T 19 g ∧ (∀ i, (p.coeff i).natAbs ≤ T 19 g) ∧ aeval x p = 0 := by
  have b : mulHeight₁ x ≤ (3 ^ (g * finrank ℚ K) : ℕ) := by
    rw [← Real.exp_log (mulHeight₁_pos x)]
    refine (Real.exp_le_exp.2 h).trans ?_
    rw [← Nat.cast_mul, ← Real.exp_one_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have w844682 : Le 3 (T 12 g) (3 ^ (g * finrank ℚ K)) := Le.pow Le.v952775 ((Le.v570375 (w718892 12 le_rfl)).mul (Le.v570375 r))
  have H1 : 1 ≤ 3 ^ (g * finrank ℚ K) := Nat.one_le_pow _ _ three_pos
  generalize 3 ^ (g * finrank ℚ K) = H at b w844682 H1
  obtain ⟨n, n0, l, i⟩ := exists_nat_le_mulHeight₁ x
  obtain ⟨d, c⟩ := w399838.K.w669762.v182749 i (Nat.mul_le_mul H1 H1) fun φ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul (l.trans b) ((v602423 x φ).trans b) (norm_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(minpoly ℤ ((n : K) * x)).comp (C (n : ℤ) * X), fun z => ?_, (natDegree_le_iff_coeff_eq_zero.2 fun j u => ?_).trans (d.trans (w161764 r)),
    fun j => ?_, by simp [aeval_comp]⟩
  · have := comp_C_mul_X_coeff (p := minpoly ℤ ((n : K) * x)) (r := n) (n := (minpoly ℤ ((n : K) * x)).natDegree)
    rw [z, coeff_zero, (minpoly.monic i).coeff_natDegree, one_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 n0) this.symm
  · rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt u, zero_mul]
  rw [comp_C_mul_X_coeff]
  rcases lt_or_ge (minpoly ℤ ((n : K) * x)).natDegree j with u | u
  · simp [coeff_eq_zero_of_natDegree_lt u]
  have c' := c j
  rw [← Int.natCast_natAbs, Nat.cast_le] at c'
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.mul_le_mul c' (Nat.pow_le_pow_left (Nat.cast_le.1 (l.trans b)) j)).trans ((mul_assoc _ _ _).trans_le (w560616 7 12 ?_))
  exact ((w844682.mul w844682).pow (Le.v570375 r)).mul (((Le.v570375 r).pow (Le.v570375 r)).mul (w844682.pow (Le.v570375 ((u.trans d).trans r))))
end w930540.w495262
namespace w930540
open w495262 Polynomial Module IntermediateField
open w744256 (w340002 v154339)
open w456828 (T Le w560616 w718892 w161764)
theorem v952775 : w181703 := fun g => by
  obtain ⟨s, e, c⟩ := w361913 g
  choose! P p0 p1 p2 w042049 using fun a (h : w536022 g a) => w095416.1 h
  have q : ∀ z ∈ s, ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval z q = 0 := fun z m => ⟨(P z).map (algebraMap ℤ ℚ),
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 (p0 z (e.ge m)), natDegree_map_le.trans (p1 z (e.ge m)),
    (aeval_map_algebraMap ℚ z _).trans (w042049 z (e.ge m))⟩
  have fd : FiniteDimensional ℚ (w036667 g) := by
    rw [w036667, e]
    exact finiteDimensional_adjoin fun z m => let ⟨q, a, _, b⟩ := q z m; IsAlgebraic.isIntegral ⟨q, a, b⟩
  have r : finrank ℚ (w036667 g) ≤ T 12 g := by
    rw [w036667, e]
    exact (w495262.v301926 s q).trans (w560616 2 10 ((Le.v570375 (w718892 10 le_rfl)).pow (Le.v570375 c)))
  haveI w086941 : NumberField (w036667 g) := { to_finiteDimensional := fd }
  have hq : ∀ x : w036667 g, v154339 x.1 = Height.logHeight₁ x / finrank ℚ (w036667 g) := w744256.w570065.w894305 ⟨w036667 g, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ (w036667 g) := Nat.cast_pos.2 finrank_pos
  have ev : ∀ (x : (w036667 g)) (p : ℤ[X]), aeval x.1 p = (aeval x p).1 := aeval_algHom_apply (algebraMap (w036667 g) w340002).toIntAlgHom
  have m : ∀ a, w536022 g a → a ∈ (w036667 g) := fun a h => subset_adjoin ℚ {a | w536022 g a} h
  have z : ∀ a h, aeval (⟨a, m a h⟩ : (w036667 g)) (P a) = 0 := fun a h => Subtype.ext ((ev _ _).symm.trans (w042049 a h))
  refine ⟨by rw [e, Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 c,
    fun a h => (hq ⟨a, m a h⟩).trans_le ((div_le_iff₀ d0).2 (ht (p0 a h) (z a h) (p2 a h))), fun a u h => ?_,
    fun _ => w324344, fun n h => ⟨MvPolynomial.X () - MvPolynomial.C n, fun o => ?_, ?_, by simp⟩, fun a h => ?_,
    w086941, w161764 r, ?_⟩
  · obtain ⟨p, a0, a1, a2, a3⟩ := v037707 (K := (w036667 g)) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
    exact w456828.B.Z.w979580 (w324344 ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩) (w560616 1 19 ((Le.v570375 le_rfl).add Le.v952775))
  · simpa using congrArg (MvPolynomial.eval fun _ => n + 1) o
  · rcases g with _ | g
    · rw [show n = 0 by omega, map_zero, sub_zero]; exact w456828.B.Z.w034423 _
    · exact w456828.B.Z.w053666 (w456828.B.Z.w236634 (w456828.B.Z.w034423 _)) (w456828.B.Z.w932599 (h.trans Nat.lt_two_pow_self.le))
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (w036667 g), mem_fixedField_iff]
    exact fun σ u => h σ fun c v => (IntermediateField.mem_fixingSubgroup_iff _ _).1 u c (m c v)
  · have n : ∀ j, w536022 g (s.equivFin.symm j).1 := fun j => e.ge (s.equivFin.symm j).2
    refine (w739387 (K := (w036667 g)) (h := 2 ^ g) (t := T 12 g) (fun j => ((P (s.equivFin.symm j).1).leadingCoeff : (w036667 g)) * ⟨_, m _ (n j)⟩)
      (fun j => int (z _ (n j))) (fun φ ψ u => adjoin_algHom_ext ℚ fun x v => ?_)
      (fun φ j => (conj (p0 _ (n j)) (z _ (n j)) φ).trans (Nat.cast_le.2 (p2 _ (n j)))) (le_trans (by norm_num) (w456828.w896229 12 g)) (w161764 c)
      (w560616 2 0 (Le.pow Le.v952775 (Le.v570375 (w718892 0 le_rfl)))) r).trans (w560616 4 12 (Le.pow Le.v952775 ((Le.v570375 le_rfl).pow Le.v952775)))
    have := u (s.equivFin ⟨x, e.le v⟩)
    simp only [Equiv.symm_apply_apply, map_mul, map_intCast] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (p0 x v))) this
end w930540

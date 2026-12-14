import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

theorem w413095 {L : Type} [Field L] [NumberField L] (v : FinitePlace L) (c : ℕ → L)
    (x : L) (hx : 1 ≤ v x) (hc : ∀ i, v (c i) ≤ 1) (k : ℕ) :
    ∀ m ≤ k + 1, v (∑ i ∈ Finset.range m, c i * x ^ i) ≤ v x ^ k := by
  intro m
  induction m with
  | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty, map_zero]; positivity
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ]
    refine (FinitePlace.add_le v _ _).trans (max_le (ih (by omega)) ?_)
    rw [map_mul, map_pow]
    calc v (c m) * v x ^ m ≤ 1 * v x ^ k :=
          mul_le_mul (hc m) (pow_le_pow_right₀ hx (by omega)) (pow_nonneg (apply_nonneg _ _) _)
            zero_le_one
      _ = v x ^ k := one_mul _

theorem w417558 {L : Type} [Field L] [NumberField L] (v : FinitePlace L)
    (p : L[X]) (hp : p.Monic) (hc : ∀ i, v (p.coeff i) ≤ 1) (x : L) (hx : p.eval x = 0) :
    v x ≤ 1 := by
  by_contra h
  push Not at h
  have hn : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hp h0, eval_one] at hx
    exact one_ne_zero hx
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hx
  have hxn : x ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    linear_combination hx
  have hle := w413095 v p.coeff x h.le hc (p.natDegree - 1) p.natDegree (by omega)
  have h1 : v x ^ p.natDegree ≤ v x ^ (p.natDegree - 1) := by
    rw [← map_pow, hxn, map_neg_eq_map]; exact hle
  have h2 : v x ^ (p.natDegree - 1) < v x ^ p.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

theorem w957126 {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) (hp : ∏ i ∈ s, f i = 1) (k : ι) (hk : k ∈ s) :
    f k = 1 := by
  classical
  rw [← Finset.mul_prod_erase s f hk] at hp
  have hle : ∏ i ∈ s.erase k, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_of_mem_erase hi))
      (fun i hi => h1 i (Finset.mem_of_mem_erase hi))
  have hm := mul_le_mul_of_nonneg_left hle (h0 k hk)
  linarith [h1 k hk]

theorem w606633 : w148084 := by
  intro hD hP F L _ _ _ _ _ d f α hf hα hinj
  have hE := (hP.2.2.1 F L).2.2
  have : FaithfulSMul F L :=
    (faithfulSMul_iff_algebraMap_injective F L).mpr (algebraMap F L).injective
  constructor
  · have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    set g : F[X] := C f.leadingCoeff⁻¹ * f with w799495
    have hgm : g.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
    have w939040 : w905247 g α := by
      unfold w905247 at hα ⊢
      rw [hgm.leadingCoeff, map_one, C_1, one_mul, w799495, Polynomial.map_mul, Polynomial.map_C, hα,
        ← mul_assoc, ← C_mul, ← map_mul, inv_mul_cancel₀ hlc, map_one, C_1, one_mul]
    have hdisc : g.discr ≠ 0 := by
      intro h0
      have h := (hD F L g d α hgm.ne_zero w939040).2
      rw [h0, map_zero, hgm.leadingCoeff, map_one, one_pow, one_mul] at h
      refine (Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
        pow_ne_zero _ (sub_ne_zero.mpr fun he => (Finset.mem_Ioi.mp hj).ne (hinj he))) h.symm
    refine ((Set.Finite.biUnion (Finset.finite_toSet g.support) fun i hi =>
      FinitePlace.hasFiniteMulSupport (mem_support_iff.mp hi)).union
        (FinitePlace.hasFiniteMulSupport hdisc)).subset ?_
    intro w hw
    by_contra hS
    simp only [Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or, not_exists,
      not_not, Finset.mem_coe] at hS
    apply hw
    refine ⟨1, 0, f.leadingCoeff⁻¹, g, one_ne_zero, by simp [w799495], hgm, fun i => ?_, hS.2⟩
    by_cases hi : i ∈ g.support
    · exact (hS.1 i hi).le
    · rw [notMem_support_iff.mp hi, map_zero]; exact zero_le_one
  · rintro w ⟨a, b, c, g, ha, w799495, hg, w639332, hdisc⟩
    refine ⟨a, b, ha, ?_⟩
    intro v w573381
    set φ := algebraMap F L with hφ
    have ha' : φ a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    set β : Fin d → L := fun i => (α i - φ b) / φ a with hβ
    have hfac : ∀ i, (X - C (α i)).comp (C (φ a) * X + C (φ b)) = C (φ a) * (X - C (β i)) := by
      intro i
      have h : φ a * β i = α i - φ b := by simp only [hβ]; field_simp
      rw [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, h, C_sub]
      ring
    have w428092 : g.map φ = C (φ c * φ f.leadingCoeff * φ a ^ d) * ∏ i, (X - C (β i)) := by
      unfold w905247 at hα
      rw [w799495, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hα]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        mul_comp, C_comp, Polynomial.prod_comp, hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, C_mul,
        C_mul, C_pow]
      ring
    have hP1 : (∏ i, (X - C (β i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hk : φ c * φ f.leadingCoeff * φ a ^ d = 1 := by
      have h := congrArg leadingCoeff w428092
      rw [(hg.map φ).leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hP1.leadingCoeff, mul_one] at h
      exact h.symm
    rw [hk, C_1, one_mul] at w428092
    have w144612 : ∀ n, v ((g.map φ).coeff n) ≤ 1 := fun n => by
      rw [coeff_map]; exact ((hE w v w573381 _).1).mpr (w639332 n)
    have hint : ∀ i, v (β i) ≤ 1 := fun i =>
      w417558 v _ (hg.map φ) w144612 _ (by
        rw [w428092, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    have hR : w905247 g β := by
      unfold w905247
      rw [hg.leadingCoeff, map_one, C_1, one_mul]; exact w428092
    have hdis := (hD F L g d β hg.ne_zero hR).2
    rw [hg.leadingCoeff, map_one, one_pow, one_mul] at hdis
    have hv1 : v (φ g.discr) = 1 := ((hE w v w573381 _).2).mpr hdisc
    rw [hdis, map_prod] at hv1
    have w484462 : ∀ i j, v (β i - β j) ≤ 1 := fun i j => by
      rw [sub_eq_add_neg]
      exact (FinitePlace.add_le v _ _).trans
        (max_le (hint i) (by rw [map_neg_eq_map]; exact hint j))
    have hlt : ∀ i j, i < j → v (β i - β j) = 1 := by
      intro i j hij
      have hi := w957126 Finset.univ _
        (fun i _ => apply_nonneg _ _)
        (fun i _ => by
          rw [map_prod]
          exact Finset.prod_le_one₀ (fun j _ => apply_nonneg _ _) fun j _ => by
            rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (w484462 i j)) hv1 i (Finset.mem_univ i)
      rw [map_prod] at hi
      have hj := w957126 (Finset.Ioi i) _
        (fun j _ => apply_nonneg _ _)
        (fun j _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (w484462 i j)) hi j
        (Finset.mem_Ioi.mpr hij)
      rw [map_pow] at hj
      exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) two_ne_zero).mp hj
    intro i
    refine ⟨hint i, fun j hij => ?_⟩
    have he : (α i - α j) / φ a = β i - β j := by simp only [hβ]; ring
    rw [he]
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [← neg_sub, map_neg_eq_map]; exact hlt j i h

end w439130.w705092.v746865

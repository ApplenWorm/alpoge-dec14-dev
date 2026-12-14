import Mathlib
import P.M49818
import P.M05466
import P.M72770
import P.M95921
import P.M71648
import P.M15053
import P.M42878

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w026855

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E

noncomputable section

theorem w238294 (δ : ℕ) (hδ : 1024 ≤ δ) : w957363 δ + 1 ≤ δ ^ 15 := by
  have h1 : 11 ^ 10 ≤ δ ^ 4 := (show 11 ^ 10 ≤ 1024 ^ 4 by norm_num).trans (Nat.pow_le_pow_left hδ 4)
  have : w957363 δ ≤ δ ^ 14 := by
    unfold w957363 w687699
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ h1
      _ = δ ^ 14 := by rw [← pow_add]
  have h3 : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
  calc w957363 δ + 1 ≤ δ ^ 14 + δ ^ 14 := by omega
    _ ≤ δ ^ 15 := w451015 (by omega) (by      norm_num) (by norm_num)

theorem w371454 (δ : ℕ) (hδ : 1024 ≤ δ) (N : Polynomial w028937) (w070265 : N.natDegree ≤ w957363 δ)
    (w451192 : ∀ i, w061632 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    w153357 N ≤ 2 ^ δ ^ 314 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  rw [w802902 N _ Polynomial.supp_subset_range_natDegree_succ]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => w451192 i).trans ?_
  rw [Finset.card_range, smul_eq_mul]
  have hB : 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ δ ^ 313 := by
    have : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
      exact (Nat.add_le_add_left this _).trans (w451015 h2 (by norm_num) (by norm_num))
    exact v274435 h2 le_rfl (w224864 h1 (w921846 this) le_rfl le_rfl) (by norm_num) (by norm_num)
  exact v274435 h2 (w921846 ((Nat.succ_le_succ w070265).trans (w238294 δ hδ))) hB (by norm_num) (by norm_num)

theorem w935568 (δ T' : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) : T' + w543874 δ ≤ δ ^ 674 :=
  (Nat.add_le_add_right hT' _).trans (w451015 (by omega) (by norm_num) (by norm_num))

theorem w819269 (δ T' c : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) (hc : c ≤ 3 * δ ^ 24)
    (lam : Fin 10 → w028937) (w357419 : ∀ i, w061632 (lam i) ≤ 2 ^ (δ ^ 2)) (N w728383 : Polynomial w028937) (α β' : w028937)
    (w070265 : N.natDegree ≤ w957363 δ)
    (w451192 : ∀ i, w061632 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14))
    (hk : w728383.natDegree ≤ δ ^ 43)
    (w773064 : ∑ n ∈ Finset.range (w728383.natDegree + 1), w061632 (w728383.coeff n) ≤ 2 ^ (δ ^ 892))
    (w470264 : w061632 α ≤ 2 ^ (δ ^ 1530)) (w526626 : w061632 β' ≤ 2 ^ (δ ^ 1530)) :
    w153357 (w371478 lam (w543874 δ) T' c N w728383 α β') ≤ 2 ^ δ ^ 1533 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set T := T' + w543874 δ with w954161
  have hT := w935568 δ T' hδ hT'
  have w857782 : 1 ≤ T := by
    have : 1 ≤ w543874 δ := Nat.one_le_pow _ _ (by omega)
    omega
  have w724023 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  set P := w153357 (w220509 (w543874 δ) T c) * (2 ^ (δ ^ 2)) ^ (2 * T) + 1 with hP
  have w940141 := (w615222 lam _ hM w357419 (w543874 δ) T c).trans (Nat.le_succ _)
  refine (w662319 lam (w543874 δ) T' c N w728383 α β' P (by omega) w940141).trans ?_
  have w286934 : T.factorial ≤ 2 ^ δ ^ 1348 := w535227 h1 hT
  have hμf : (w543874 δ).factorial ≤ 2 ^ δ ^ 56 := w535227 h1 (le_of_eq rfl)
  have hc3 : (c + 1) ^ 3 ≤ 2 ^ δ ^ 26 := by
    have : c + 1 ≤ δ ^ 25 := by
      have : 3 * δ ^ 24 + 1 ≤ δ * δ ^ 24 := by
        have := Nat.one_le_pow 24 δ (by omega); nlinarith
      have e : δ ^ 25 = δ * δ ^ 24 := by rw [← pow_succ']
      omega
    exact w224864 h1 (w921846 this) (show 3 ≤ δ ^ 1 by rw [pow_one]; omega) le_rfl
  have w715732 : (100 * T) ^ T ≤ 2 ^ δ ^ 1349 := by
    have : 100 * T ≤ δ ^ 675 := by rw [← w724023]; exact Nat.mul_le_mul (by omega) hT
    exact w224864 h1 (w921846 this) hT (by norm_num)
  have w369358 : 3 * T + 1 ≤ 2 ^ δ ^ 675 := by
    refine w921846 ?_
    rw [← w724023]; nlinarith
  have w432643 : (2 ^ (δ ^ 2)) ^ (2 * T) ≤ 2 ^ δ ^ 677 := by
    have : 2 * T ≤ δ ^ 675 := by rw [← w724023]; exact Nat.mul_le_mul (by omega) hT
    exact w224864 h1 (le_refl _) this (by norm_num)
  have hb1 : (c + 1) ^ 3 * (w543874 δ).factorial ≤ 2 ^ δ ^ 57 := v274435 h2 hc3 hμf (by norm_num) (by norm_num)
  have hb2 : (c + 1) ^ 3 * (w543874 δ).factorial * T.factorial ≤ 2 ^ δ ^ 1349 :=
    v274435 h2 hb1 w286934 (by norm_num) (by norm_num)
  have w924906 : (c + 1) ^ 3 * (w543874 δ).factorial * T.factorial * (100 * T) ^ T ≤ 2 ^ δ ^ 1350 :=
    v274435 h2 hb2 w715732 (by norm_num) (by norm_num)
  have hb : w153357 (w220509 (w543874 δ) T c) ≤ 2 ^ δ ^ 1351 := (w134793 _ _ _).trans
    (v274435 h2 w369358 w924906 (by norm_num) (by norm_num))
  have hPb : P ≤ 2 ^ δ ^ 1353 :=
    w490915 h2 (v274435 (e := 1352) h2 hb w432643 (by norm_num) (by norm_num)) (show 1 ≤ 2 ^ δ ^ 0 by simp) (by norm_num) (by norm_num)
  have w248363 : P ^ w728383.natDegree ≤ 2 ^ δ ^ 1396 := w224864 h1 hPb hk (by norm_num)
  have w630199 : T.factorial ^ w728383.natDegree ≤ 2 ^ δ ^ 1391 := w224864 h1 w286934 hk (by norm_num)
  have hN := w371454 δ hδ N w070265 w451192
  have f1 : T.factorial ^ w728383.natDegree * w061632 α ≤ 2 ^ δ ^ 1531 := v274435 h2 w630199 w470264 (by norm_num) (by norm_num)
  have f2 : T.factorial ^ w728383.natDegree * w061632 α * w153357 N ≤ 2 ^ δ ^ 1532 :=
    v274435 h2 f1 hN (by norm_num) (by norm_num)
  have g1 : (∑ n ∈ Finset.range (w728383.natDegree + 1), w061632 (w728383.coeff n)) * T.factorial ^ w728383.natDegree ≤
      2 ^ δ ^ 1392 := v274435 h2 w773064 w630199 (by norm_num) (by norm_num)
  have g2 : (∑ n ∈ Finset.range (w728383.natDegree + 1), w061632 (w728383.coeff n)) * T.factorial ^ w728383.natDegree *
      P ^ w728383.natDegree ≤ 2 ^ δ ^ 1397 := v274435 h2 g1 w248363 (by norm_num) (by norm_num)
  have w731638 := v274435 h2 w526626 g2 (show 1530 < 1531 by norm_num) (by norm_num)
  exact w490915 h2 f2 w731638 (by norm_num) (by norm_num)

theorem w966977 {F : Type*} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
    (w001776 : Fin 10 → F) (w887064 : ∀ i, Core.w034681 p (w001776 i) ≤ 1) (t : F) (ht : Core.w034681 p t ≤ 1) (T' : ℕ)
    (w355795 : w028937) (Rel A : Fin 10 → Polynomial w028937) (s : Finset (Fin 10))
    (hcong : ∀ i < T', (Polynomial.C w355795 - ∑ j ∈ s, A j * Rel j).coeff i = 0)
    (hrel : ∀ j ∈ s, Core.w034681 p (((Rel j).map (ev w001776)).eval t) ≤ Core.w034681 p t ^ T') :
    Core.w034681 p (aeval w001776 w355795) ≤ Core.w034681 p t ^ T' := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.2 hcong
  have h := congrArg (fun P => (P.map (ev w001776)).eval t) hQ
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  have e : aeval w001776 w355795 = ∑ j ∈ s, ((A j).map (ev w001776)).eval t * ((Rel j).map (ev w001776)).eval t +
      t ^ T' * (Q.map (ev w001776)).eval t := by
    rw [← h]; simp [ev]
  have hpos : 0 ≤ Core.w034681 p t ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
  rw [e]
  refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F p _ _).trans (max_le ?_ ?_)
  · refine w879457 p _ _ _ hpos fun j hj => ?_
    rw [w476404]
    have ha : Core.w034681 p (((A j).map (ev w001776)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact w414985 p w001776 w887064 _ t ht
    calc _ ≤ 1 * Core.w034681 p t ^ T' := mul_le_mul ha (hrel j hj) (AbsoluteValue.nonneg _ _) zero_le_one
      _ = _ := one_mul _
  · show Core.w034681 p _ ≤ _
    rw [w476404, w063511]
    have hq : Core.w034681 p ((Q.map (ev w001776)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact w414985 p w001776 w887064 _ t ht
    calc _ ≤ Core.w034681 p t ^ T' * 1 := mul_le_mul_of_nonneg_left hq hpos
      _ = _ := mul_one _

def w031658 (z D1 : ℕ) (ι : Fin z → Fin D1) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if h : k.val < z then (ι ⟨k.val, h⟩).val else 0

theorem w514385 (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) :
    w031658 z D1 ι k = if h : k.val < z then (ι ⟨k.val, h⟩).val else 0 := by
  simp [w031658]

theorem w592862 (z D1 : ℕ) (hz : z ≤ 10) : Function.Injective (w031658 z D1) := by
  intro a b h
  funext k
  have := DFunLike.congr_fun h ⟨k.val, by omega⟩
  simp only [w514385, k.isLt, dif_pos] at this
  exact Fin.ext this

theorem w798284 (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) : w031658 z D1 ι k ≤ D1 := by
  rw [w514385]; split_ifs <;> omega

theorem w731310 (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (w031658 z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc _ ≤ ∑ _k : Fin 10, D1 := Finset.sum_le_sum fun k _ => w798284 z D1 ι k
    _ = 10 * D1 := by simp

theorem w114473 (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (w031658 z D1 ι) (1 : ℤ)).vars ⊆ w515026 z := by
  rw [vars_monomial one_ne_zero]
  intro k hk
  rw [Finsupp.mem_support_iff, w514385] at hk
  simp only [w515026, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h; exact hk (dif_neg h)

theorem w389494 (e : Fin 10 →₀ ℕ) : w061632 (monomial e (1 : ℤ)) ≤ 1 := by
  classical
  rw [w061632, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  rfl

theorem w969738 (z D1 : ℕ) (hz : z ≤ 10) (v : (Fin z → Fin D1) → ℤ) (w994948 : Fin z → Fin D1) :
    (∑ ι, v ι • monomial (w031658 z D1 ι) (1 : ℤ)).coeff (w031658 z D1 w994948) = v w994948 := by
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single w994948 (fun b _ hb => by rw [if_neg ((w592862 z D1 hz).ne hb), mul_zero])
    (by simp)]
  simp

theorem w031171 (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (w031658 z D1 ι) (1 : ℤ)).vars ⊆ w515026 z := by
  classical
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun ι _ => ?_)
  rw [smul_eq_C_mul]
  refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) (w114473 z D1 ι))

theorem w304924 (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (w031658 z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ =>
    (totalDegree_smul_le _ _).trans (w731310 z D1 ι))

theorem w873757 (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) (B : ℕ) (w573381 : ∀ ι, (v ι).natAbs ≤ B) :
    w061632 (∑ ι, v ι • monomial (w031658 z D1 ι) (1 : ℤ)) ≤ D1 ^ z * B := by
  refine ((w527606 _ _ _ _).1).trans ?_
  calc _ ≤ ∑ _ι : Fin z → Fin D1, B := Finset.sum_le_sum fun ι _ => by
        rw [smul_eq_C_mul]
        refine (w311333 _ _).trans ?_
        calc _ ≤ (v ι).natAbs * 1 := Nat.mul_le_mul (w329629 _) (w389494 _)
          _ ≤ B := by rw [mul_one]; exact w573381 ι
    _ = D1 ^ z * B := by simp

theorem w189504 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (w028712 j c i).vars ⊆ {i, j} := by
  classical
  unfold w028712
  split_ifs
  · refine (vars_sub_subset _).trans (Finset.union_subset ?_ ?_)
    · rw [vars_X]; simp
    · refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) ?_)
      rw [vars_X]; simp
  · rw [vars_X]; simp

end
end w733392.X.w026855

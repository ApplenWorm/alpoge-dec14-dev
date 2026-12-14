import Mathlib
import P.M28223
import P.M72940
import P.M55562
import P.M11879
import P.M09605
import P.M04592
import P.M09192
import P.M37046
import P.M69847
import P.M67909
import P.M34172

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.w849443.w859993

open IntermediateField Polynomial Height

noncomputable section

theorem w894085 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Fintype ι] (r : ι → K) : logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let e := Fintype.equivFin ι
  have h1 := w211692.w849443.w762799.w936684 (r ∘ e.symm)
  rw [logHeight_comp_equiv] at h1
  have h2 : ∑ i : Fin (Fintype.card ι), logHeight₁ ((r ∘ e.symm) i) = ∑ i, logHeight₁ (r i) :=
    Equiv.sum_comp e.symm (fun i => logHeight₁ (r i))
  linarith

theorem w229297 {K : Type*} [Field K] [AdmissibleAbsValues K] (δ : ℕ) (φ : K) :
    logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) ≤ δ * logHeight₁ φ := by
  classical
  let x : Fin δ → Fin 2 → K := fun _ => ![φ, 1]
  have hx : ∀ a, x a ≠ 0 := fun a h0 =>
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin (δ + 1) → (Fin δ → Fin 2) := fun j a => if (a : ℕ) < j then 0 else 1
  have hT : (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a)) ∘ f =
      fun j : Fin (δ + 1) => φ ^ (j : ℕ) := by
    ext j
    have hj := j.isLt
    have e1 : ∀ a : Fin δ, x a (f j a) = if (a : ℕ) < j then φ else 1 := by
      intro a
      simp only [x, f]
      split_ifs <;> rfl
    simp only [Function.comp_apply, e1]
    rw [Fin.prod_univ_eq_prod_range (fun a => if a < (j : ℕ) then φ else 1) δ, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
    have hf : (Finset.range δ).filter (fun a => a < (j : ℕ)) = Finset.range j := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  have h1 := logHeight_comp_le f (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem w510468 {K : Type*} [Field K] [AdmissibleAbsValues K] (d δ : ℕ)
    (hd : 1 ≤ d) (A : Fin (d + 1) × Fin (δ + 1) → K) (φ y : K)
    (hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ ^ (j : ℕ) ≠ 0)
    (h : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)) * y ^ (i : ℕ) = 0) :
    logHeight₁ y ≤ (totalWeight K : ℝ) * Real.log d + (totalWeight K : ℝ) * Real.log (δ + 1) +
      ∑ w842588, logHeight₁ (A w842588) + δ * logHeight₁ φ := by
  let r : Fin (d + 1) → K := fun i => ∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)
  have w371883 := w211692.w849443.w762799.w867356 d hd r hr y h
  have w372449 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : logHeight₁ y ≤ Real.log ((d : ℝ) ^ totalWeight K * mulHeight r) :=
    Real.log_le_log (mulHeight₁_pos _) w371883
  rw [Real.log_mul (pow_ne_zero _ w372449) (mulHeight_ne_zero r), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at h1
  have h2 : logHeight r ≤ totalWeight K * Real.log (Nat.card (Fin (δ + 1))) + logHeight A +
      logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) :=
    logHeight_linearMap_apply_le A (fun j : Fin (δ + 1) => φ ^ (j : ℕ))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h2
  have h3 := w894085 A
  have h4 := w229297 δ φ
  linarith

end

end w211692.w849443.w859993

namespace w211692.w849443.w859993

open IntermediateField Polynomial Height

noncomputable section

theorem w896951 (φ y : ℂ) (G : Polynomial (Polynomial ℂ)) :
    Polynomial.evalEval φ y G = (G.map (Polynomial.evalRingHom φ)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.evalEval_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.evalEval]

theorem w916115 : w211692.w849443.w678560 := by
  intro G δ halg w795580
  classical
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + Real.log ((δ : ℝ) + 1) +
    ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      w733392.v818239 ((G.coeff i).coeff j), ?_⟩
  intro φ y hφ w432456 w713276
  set f := G.map (Polynomial.evalRingHom φ) with hf
  have w639332 : ∀ i, f.coeff i = ∑ j ∈ Finset.range (δ + 1), (G.coeff i).coeff j * φ ^ j := by
    intro i
    rw [hf, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (w795580 i))]
  have hfy : f.eval y = 0 := by rw [← w896951]; exact w432456
  have w547617 : f.natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have w783849 : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero w783849
    rw [hC, Polynomial.eval_C] at hfy
    apply w713276
    rw [hC, hfy, map_zero]
  have w013210 : ∀ L : IntermediateField ℚ ℂ, φ ∈ L →
      (∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L) → ∀ n, f.coeff n ∈ L := by
    intro L w330347 w977443 n
    by_cases hn : n ≤ G.natDegree
    · rw [w639332]
      exact sum_mem fun j hj => mul_mem (w977443 n hn j (by
        have := Finset.mem_range.mp hj; omega)) (pow_mem w330347 _)
    · rw [hf, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _
  let T : Finset ℂ := insert φ ((Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1)).image
    (fun w842588 : ℕ × ℕ => (G.coeff w842588.1).coeff w842588.2))
  have w738136 : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hφ
    · obtain ⟨w842588, _, rfl⟩ := Finset.mem_image.mp hz
      exact halg _ _
  have w467158 : ∀ L : IntermediateField ℚ ℂ, (∀ z ∈ T, z ∈ L) →
      ∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L := by
    intro L hL i hi j hj
    have hij : ((i, j) : ℕ × ℕ) ∈ Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact hL _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun w842588 : ℕ × ℕ => (G.coeff w842588.1).coeff w842588.2) hij))
  obtain ⟨w042989, hF0, hm0⟩ := w211692.w849443.w762799.w337785 T w738136
  have w745425 : IsAlgebraic ℚ y := by
    have : Algebra.IsAlgebraic ℚ w042989 := Algebra.IsAlgebraic.of_finite ℚ w042989
    have hlift : f ∈ Polynomial.lifts (algebraMap w042989 ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨f.coeff n, w013210 w042989 (hm0 φ (Finset.mem_insert_self _ _)) (w467158 w042989 hm0) n⟩, rfl⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply w713276
      rw [← hg, Polynomial.map_zero]
    have w067769 : IsAlgebraic w042989 y :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hfy]⟩
    exact IsAlgebraic.restrictScalars ℚ w067769
  obtain ⟨F, hF, hm⟩ := w211692.w849443.w762799.w337785 (insert y T) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact w745425
    · exact w738136 z hz)
  have : NumberField F := {}
  have w459353 : ∀ z ∈ T, z ∈ F := fun z hz => hm z (Finset.mem_insert_of_mem hz)
  have w295084 := w467158 F w459353
  set d := f.natDegree with w223204
  have hA1 : ∀ i : Fin (d + 1), (i : ℕ) ≤ G.natDegree := fun i => by
    have := i.isLt
    omega
  have hA2 : ∀ j : Fin (δ + 1), (j : ℕ) ≤ δ := fun j => Nat.lt_succ_iff.mp j.isLt
  let A : Fin (d + 1) × Fin (δ + 1) → F := fun w842588 =>
    ⟨(G.coeff w842588.1).coeff w842588.2, w295084 _ (hA1 w842588.1) _ (hA2 w842588.2)⟩
  let φ' : F := ⟨φ, w459353 φ (Finset.mem_insert_self _ _)⟩
  let y' : F := ⟨y, hm y (Finset.mem_insert_self _ _)⟩
  have w908846 : ∀ i : Fin (d + 1),
      algebraMap F ℂ (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) = f.coeff i := by
    intro i
    rw [map_sum, w639332, ← Fin.sum_univ_eq_sum_range (fun j => (G.coeff i).coeff j * φ ^ j)]
    simp only [map_mul, map_pow]
    rfl
  have hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ' ^ (j : ℕ) ≠ 0 := by
    intro h0
    have h1 := w908846 (Fin.last d)
    rw [h0, map_zero, Fin.val_last] at h1
    exact w713276 (Polynomial.leadingCoeff_eq_zero.mp h1.symm)
  have hsum : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) * y' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow, w908846]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfy
    exact hfy
  have hL := w510468 d δ hd A φ' y' hr hsum
  rw [w211692.w849443.w762799.w156042 F] at hL
  have hn := w211692.w849443.w762799.w570976 F
  set n : ℝ := (Module.finrank ℚ F : ℝ) with w955801
  have hy : w733392.v818239 y = logHeight₁ y' / n := w211692.w849443.w762799.w975590 F y'
  have w362033 : w733392.v818239 φ = logHeight₁ φ' / n := w211692.w849443.w762799.w975590 F φ'
  have w318764 : ∀ w842588, w733392.v818239 ((G.coeff w842588.1).coeff w842588.2) = logHeight₁ (A w842588) / n :=
    fun w842588 => w211692.w849443.w762799.w975590 F (A w842588)
  have key : w733392.v818239 y ≤ Real.log d + Real.log (δ + 1) +
      ∑ w842588 : Fin (d + 1) × Fin (δ + 1), w733392.v818239 ((G.coeff w842588.1).coeff w842588.2) + δ * w733392.v818239 φ := by
    rw [hy, w362033, Finset.sum_congr rfl (fun w842588 _ => w318764 w842588), ← Finset.sum_div]
    have e1 := div_le_div_of_nonneg_right hL hn.le
    have e2 : (n * Real.log d + n * Real.log (δ + 1) + ∑ w842588, logHeight₁ (A w842588) +
        δ * logHeight₁ φ') / n = Real.log d + Real.log (δ + 1) + (∑ w842588, logHeight₁ (A w842588)) / n +
        δ * (logHeight₁ φ' / n) := by
      rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hn.ne',
        mul_div_cancel_left₀ _ hn.ne', mul_div_assoc]
    linarith
  have w714531 : Real.log d ≤ Real.log ((G.natDegree : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
    have : (d : ℝ) ≤ G.natDegree := by exact_mod_cast w547617
    linarith
  have w325597 : ∑ w842588 : Fin (d + 1) × Fin (δ + 1), w733392.v818239 ((G.coeff w842588.1).coeff w842588.2) ≤
      ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        w733392.v818239 ((G.coeff i).coeff j) := by
    have inner : ∀ i : ℕ, ∑ j : Fin (δ + 1), w733392.v818239 ((G.coeff i).coeff j) =
        ∑ j ∈ Finset.range (δ + 1), w733392.v818239 ((G.coeff i).coeff j) :=
      fun i => Fin.sum_univ_eq_sum_range (fun j => w733392.v818239 ((G.coeff i).coeff j)) (δ + 1)
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [inner]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range (δ + 1), w733392.v818239 ((G.coeff i).coeff j)) (d + 1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact Finset.sum_nonneg fun j _ => w211692.w849443.w762799.w663510 _ (halg _ _)
  linarith

end

end w211692.w849443.w859993

namespace w211692.w849443.w859993

open w211692

noncomputable section

theorem w119897 (z : w099071.w340002) : IsAlgebraic ℚ (algebraMap w099071.w340002 ℂ z) :=
  mem_algebraicClosure_iff.1 z.2

theorem w890401 {n k : ℕ} (p : Ideal (w840895 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ w172572 p) :
    P ∈ w245186 p := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  intro F hF
  have h1 : MvPolynomial.aeval (fun v => algebraMap w099071.w340002 ℂ (Q v)) F =
      algebraMap w099071.w340002 ℂ (MvPolynomial.eval Q F) := by
    rw [MvPolynomial.aeval_def]
    show _ = algebraMap w099071.w340002 ℂ (MvPolynomial.eval₂ (RingHom.id _) Q F)
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [h1, hQ F hF, map_zero]

theorem w675133 {n k : ℕ} (p : Ideal (w840895 n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ w172572 p)
    (w : Fin n ⊕ Fin k) : IsAlgebraic ℚ (P w) := by
  obtain ⟨Q, -, -, rfl⟩ := hP
  exact w119897 (Q w)

theorem w638655 {n k : ℕ} (p : Ideal (w840895 n k)) (hp : p.IsPrime) (v : Fin n ⊕ Fin k)
    (w573381 : v ∈ w119097 p) (w : Polynomial w099071.w340002) (hw : w ≠ 0) :
    Polynomial.aeval (MvPolynomial.X v : w840895 n k) w ∉ p := by
  have hv' : ∀ a : w099071.w340002, (MvPolynomial.X v - MvPolynomial.C a : w840895 n k) ∉ p := w573381
  intro w823039
  rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at w823039
  rcases hp.mem_or_mem w823039 with h | h
  · apply hp.ne_top
    refine p.eq_top_of_isUnit_mem h ?_
    rw [Polynomial.aeval_C]
    exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
  · obtain ⟨q, hq, w071167⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 h
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hv' r (by simpa using w071167)

def w252928 (w579066 : Polynomial w099071.w340002) (w400965 : Polynomial (Polynomial w099071.w340002)) :
    Polynomial (Polynomial w099071.w340002) :=
  Polynomial.C w579066 - Polynomial.X * w400965

theorem w567756 (w364377 : w825489) (w707145 : w851296) (h5 : w678560) {n k : ℕ} (p : Ideal (w840895 n k)) (hp : w228761 p)
    (v : Fin n ⊕ Fin k) (w573381 : v ∈ w119097 p) (w : Fin n ⊕ Fin k) :
    ∃ (δ : ℕ) (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), E.Finite ∧
      ∀ P ∈ w172572 p, P ∉ E → w733392.v818239 (P w) ≤ δ * w733392.v818239 (P v) + C := by
  classical
  by_cases hw : (MvPolynomial.X w : w840895 n k) ∈ p
  · refine ⟨0, w733392.v818239 (0 : ℂ), ∅, Set.finite_empty, fun P hP _ => ?_⟩
    have h0 : P w = 0 := by
      have := w890401 p P hP _ hw
      simpa using this
    rw [h0]
    simp
  · obtain ⟨w579066, w400965, hw0, hG⟩ := w364377 n k p hp v w573381 (MvPolynomial.X w) hw
    let H : Polynomial (Polynomial ℂ) :=
      (w252928 w579066 w400965).map (Polynomial.mapRingHom (algebraMap w099071.w340002 ℂ))
    let δ := H.support.sup fun i => (H.coeff i).natDegree
    have halg : ∀ i j : ℕ, IsAlgebraic ℚ ((H.coeff i).coeff j) := by
      intro i j
      simp only [H, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact w119897 _
    have w795580 : ∀ i : ℕ, (H.coeff i).natDegree ≤ δ := by
      intro i
      by_cases hi : i ∈ H.support
      · exact Finset.le_sup (f := fun i => (H.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp
    obtain ⟨C, hC⟩ := h5 H δ halg w795580
    have hF := w638655 p hp.1 v w573381 w579066 hw0
    refine ⟨δ, C, {P | P ∈ w245186 p ∧ MvPolynomial.aeval P
      (Polynomial.aeval (MvPolynomial.X v : w840895 n k) w579066) = 0}, (w707145 n k p hp _ hF).1, ?_⟩
    intro P hP w647901
    have hPG := w890401 p P hP
    have hwv : Polynomial.aeval (P v) w579066 ≠ 0 := by
      intro h0
      apply w647901
      refine ⟨hPG, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact h0
    have hrel := hPG _ hG
    rw [w211692.w849443.w136443.w985655, MvPolynomial.aeval_X] at hrel
    have w432456 : Polynomial.evalEval (P v) (P w) H = 0 := by
      simp only [H]
      rw [w211692.w849443.w136443.w370234]
      simp only [w252928, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact hrel
    have w713276 : H.map (Polynomial.evalRingHom (P v)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 0) h0
      simp only [H, w252928, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.eval_map] at h1
      apply hwv
      rw [Polynomial.aeval_def]
      exact h1
    exact hC (P v) (P w) (w675133 p P hP v) w432456 w713276

theorem w720454 (w364377 : w825489) (w707145 : w851296) (h5 : w678560) : w211692.w849443.w836303 := by
  intro n k p hp v w573381
  classical
  choose δ C E hE hb using fun w => w567756 w364377 w707145 h5 p hp v w573381 w
  have hS : 0 ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.sum_nonneg fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  refine ⟨∑ w, ((δ w : ℝ) + |C w|) + 1, ⋃ w, E w, by linarith, Set.finite_iUnion hE, ?_⟩
  intro P hP w647901 w
  have w106157 : P ∉ E w := fun h => w647901 (Set.mem_iUnion.mpr ⟨w, h⟩)
  have h1 := hb w P hP w106157
  have h0 : 0 ≤ w733392.v818239 (P v) := w211692.w849443.w762799.w663510 _ (w675133 p P hP v)
  have hle : (δ w : ℝ) + |C w| ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.single_le_sum (f := fun w => (δ w : ℝ) + |C w|)
      (fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  have w524708 := le_abs_self (C w)
  have e1 := mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ w733392.v818239 (P v) + 1)
  have e2 := mul_nonneg (abs_nonneg (C w)) h0
  have w694113 : (0 : ℝ) ≤ δ w := Nat.cast_nonneg _
  nlinarith

end

end w211692.w849443.w859993

namespace w211692.w849443.w859993

theorem w455471 : w211692.w849443.w836303 := w720454 w211692.w849443.w136443.w962441 w211692.w849443.w136443.w298546 w916115

end w211692.w849443.w859993

namespace w211692.w849443.w859993

open Polynomial

noncomputable section

theorem w885977 (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.symm

theorem w938214 : w733392.v818239 (1 : ℂ) = 0 := by
  have h := w211692.w849443.w762799.w194202 (1 : ℂ) 0 isAlgebraic_one
  simpa using h

theorem w799838 (u : ℂ) (j : ℕ) (hu : IsAlgebraic ℚ u) : w733392.v818239 (u ^ j) ≤ j * w733392.v818239 u := by
  have h := w211692.w849443.w762799.w194202 u (j : ℤ) hu
  rw [zpow_natCast] at h
  rw [h]
  simp

theorem w946784 (s : Multiset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    w733392.v818239 s.prod ≤ (s.map w733392.v818239).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [w938214]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, IsAlgebraic ℚ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hp : IsAlgebraic ℚ s.prod := by
      rw [w885977]
      exact multiset_prod_mem s fun z hz => (w885977 z).1 (hs' z hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have := w211692.w849443.w762799.w359426 a s.prod ha hp
    linarith [ih hs']

theorem w765292 (a : ℕ) : w733392.v818239 (a : ℂ) ≤ (a : ℝ) + 1 := by
  have h1 := w211692.w849443.w762799.w883685 (a : ℚ)
  have h2 := w211692.w849443.w762799.w160270 (a : ℤ) (a + 1) (by simp) (by omega)
  have e1 : (((a : ℚ)) : ℂ) = (a : ℂ) := Rat.cast_natCast a
  have e2 : ((a : ℤ) : ℚ) = (a : ℚ) := Int.cast_natCast a
  rw [e1] at h1
  rw [e2] at h2
  rw [h1]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
  push_cast at h2 h3
  linarith

theorem w250281 {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ m * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ => h _ _
    _ = m * D := by simp

theorem w921179 (f g : Polynomial (Polynomial ℂ)) (D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (Polynomial.resultant f g).natDegree ≤ (f.natDegree + g.natDegree) * D := by
  unfold Polynomial.resultant
  apply w250281
  intro i j
  simp only [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    simp only [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem w807065 (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a : ℂ) :
    (Polynomial.resultant Φ G).eval a =
      ((Φ.map (evalRingHom a)).roots.map fun y => evalEval a y G).prod := by
  have hm : (Φ.map (evalRingHom a)).natDegree = Φ.natDegree := hΦ.natDegree_map _
  have h1 : (evalRingHom a) (Polynomial.resultant Φ G Φ.natDegree G.natDegree) =
      Polynomial.resultant (Φ.map (evalRingHom a)) (G.map (evalRingHom a)) Φ.natDegree
        G.natDegree := (Polynomial.resultant_map_map Φ G Φ.natDegree G.natDegree _).symm
  rw [← coe_evalRingHom, h1]
  conv_lhs => rw [← hm]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hΦ.map _).leadingCoeff, one_pow, one_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  exact (w896951 a y G).symm

theorem w040887 (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a y : ℂ) :
    y ∈ (Φ.map (evalRingHom a)).roots ↔ evalEval a y Φ = 0 := by
  rw [Polynomial.mem_roots (hΦ.map _).ne_zero, Polynomial.IsRoot.def, w896951]

theorem w559453 (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (x y : ℂ)
    (h1 : evalEval x y Φ = 0) (h2 : evalEval x y G = 0) :
    (Polynomial.resultant Φ G).eval x = 0 := by
  rw [w807065 Φ G hΦ]
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨y, (w040887 Φ hΦ x y).mpr h1, h2⟩

theorem w982543 (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (h0 : Polynomial.resultant Φ G = 0) (a : ℂ) :
    ∃ y : ℂ, evalEval a y Φ = 0 ∧ evalEval a y G = 0 := by
  have h := w807065 Φ G hΦ a
  rw [h0, eval_zero] at h
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h.symm)
  exact ⟨y, (w040887 Φ hΦ a y).mp hy, hy0⟩

theorem w439418 (N : ℕ) (hN : 2 ≤ N) (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ w099071.w528275 N x y) :
    Polynomial.resultant Φ (Polynomial.X - Polynomial.C Polynomial.X) ≠ 0 := by
  intro h0
  have w264725 : ∀ a : ℂ, w099071.w528275 N a a := by
    intro a
    obtain ⟨y, h1, h2⟩ := w982543 Φ _ hΦ h0 a
    have hy : y = a := by
      simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X] at h2
      exact sub_eq_zero.mp h2
    rw [hy] at h1
    exact (hiff a a).mp h1
  have hfin := w099071.C.w504419 N hN
  have : {x : ℂ | w099071.w528275 N x x} = Set.univ := Set.eq_univ_of_forall w264725
  rw [this] at hfin
  exact Set.infinite_univ hfin

end

end w211692.w849443.w859993

namespace w211692.w849443.w859993

open Polynomial

noncomputable section

theorem w868863 (G : Polynomial (Polynomial ℂ)) (δ : ℕ)
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) (w795580 : ∀ i, (G.coeff i).natDegree ≤ δ)
    (a y : ℂ) (ha : IsAlgebraic ℚ a) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (evalEval a y G) ∧
    w733392.v818239 (evalEval a y G) ≤ Real.log ((G.natDegree : ℝ) + 1) +
      ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        w733392.v818239 ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * (δ * w733392.v818239 a + G.natDegree * w733392.v818239 y) := by
  classical
  set n := G.natDegree with hn
  have w577774 : ∀ l j : ℕ, IsAlgebraic ℚ ((G.coeff l).coeff j * a ^ j * y ^ l) := fun l j =>
    (w885977 _).2 (mul_mem (mul_mem ((w885977 _).1 (halg l j)) (pow_mem ((w885977 _).1 ha) _))
      (pow_mem ((w885977 _).1 hy) _))
  have w908429 : ∀ l : ℕ, IsAlgebraic ℚ
      (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) := fun l =>
    (w885977 _).2 (sum_mem fun j _ => (w885977 _).1 (w577774 l j))
  have heq : evalEval a y G = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (δ + 1),
      (G.coeff l).coeff j * a ^ j * y ^ l := by
    rw [w896951, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (w795580 l)),
      Finset.sum_mul]
  have ha0 := w211692.w849443.w762799.w663510 a ha
  have hy0 := w211692.w849443.w762799.w663510 y hy
  refine ⟨heq ▸ (w885977 _).2 (sum_mem fun l _ => (w885977 _).1 (w908429 l)), ?_⟩
  rw [heq]
  have h1 := w211692.w849443.w762799.w967488 (Finset.range (n + 1)) _ (fun l _ => w908429 l)
  have h2 : ∀ l ∈ Finset.range (n + 1),
      w733392.v818239 (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) ≤
        Real.log ((δ : ℝ) + 1) + ∑ j ∈ Finset.range (δ + 1),
          (w733392.v818239 ((G.coeff l).coeff j) + (δ * w733392.v818239 a + n * w733392.v818239 y)) := by
    intro l hl
    have h3 := w211692.w849443.w762799.w967488 (Finset.range (δ + 1)) _ (fun j _ => w577774 l j)
    rw [Finset.card_range] at h3
    push_cast at h3
    refine h3.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hj' : j ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 := w211692.w849443.w762799.w359426 ((G.coeff l).coeff j * a ^ j) (y ^ l)
      ((w885977 _).2 (mul_mem ((w885977 _).1 (halg l j)) (pow_mem ((w885977 _).1 ha) j)))
      ((w885977 _).2 (pow_mem ((w885977 _).1 hy) l))
    have e2 := w211692.w849443.w762799.w359426 ((G.coeff l).coeff j) (a ^ j) (halg l j)
      ((w885977 _).2 (pow_mem ((w885977 _).1 ha) j))
    have w694113 := w799838 a j ha
    have w033666 := w799838 y l hy
    have w574061 : (j : ℝ) * w733392.v818239 a ≤ δ * w733392.v818239 a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') ha0
    have w727708 : (l : ℝ) * w733392.v818239 y ≤ n * w733392.v818239 y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hy0
    linarith
  rw [Finset.card_range] at h1
  push_cast at h1
  have h4 := Finset.sum_le_sum h2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  push_cast at h4
  nlinarith [h1, h4]

end

end w211692.w849443.w859993

namespace w211692.w849443.w859993

open Polynomial

noncomputable section

theorem w565458 (G : Polynomial (Polynomial ℂ))
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a z : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ z →
      IsAlgebraic ℚ (evalEval a z G) ∧ w733392.v818239 (evalEval a z G) ≤ K * (1 + w733392.v818239 a + w733392.v818239 z) := by
  classical
  obtain ⟨δ, w795580⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  have w723977 : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      w733392.v818239 ((G.coeff l).coeff j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
      w211692.w849443.w762799.w663510 _ (halg l j)
  have w143865 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
  have w522544 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have w239942 : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have w667311 : 0 ≤ Real.log ((δ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : (0 : ℝ) ≤ ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) := by positivity
  have hX : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        w733392.v818239 ((G.coeff l).coeff j) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (G.natDegree : ℝ) + 1) w667311
    linarith
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        w733392.v818239 ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * ((δ : ℝ) + G.natDegree),
    add_nonneg hX (mul_nonneg hP (by linarith)), ?_⟩
  intro a z ha hz
  obtain ⟨h1, h2⟩ := w868863 G δ halg w795580 a z ha hz
  refine ⟨h1, h2.trans ?_⟩
  have ha0 := w211692.w849443.w762799.w663510 a ha
  have w333658 := w211692.w849443.w762799.w663510 z hz
  have s1 := le_mul_of_one_le_right hX (by linarith : (1 : ℝ) ≤ 1 + w733392.v818239 a + w733392.v818239 z)
  have s2 : (δ : ℝ) * w733392.v818239 a + G.natDegree * w733392.v818239 z ≤
      ((δ : ℝ) + G.natDegree) * (1 + w733392.v818239 a + w733392.v818239 z) := by
    linarith [mul_nonneg w522544 w333658, mul_nonneg w143865 ha0]
  have w624511 := mul_le_mul_of_nonneg_left s2 hP
  linarith [s1, w624511]

theorem w548890 (w171972 : ℝ) (w221389 : 0 < w171972)
    (w775326 : ∀ (N : ℕ) (x y : ℂ), w099071.w528275 N x y → IsAlgebraic ℚ x →
      w733392.v818239 y ≤ w171972 * (w733392.v818239 x + Real.log (N : ℝ) + 1))
    (G : Polynomial (Polynomial ℂ)) (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Φ : Polynomial (Polynomial ℂ)), 1 ≤ N → Φ.Monic →
      Φ.natDegree ≤ N ^ 4 → (∀ i : ℕ, (Φ.coeff i).natDegree ≤ N ^ 4) →
      (∀ x y : ℂ, evalEval x y Φ = 0 ↔ w099071.w528275 N x y) → Polynomial.resultant Φ G ≠ 0 →
      ∀ x y : ℂ, w099071.w528275 N x y → evalEval x y G = 0 → w733392.v818239 x ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨w056596, w144644, w161219⟩ := w211692.w849443.w829583
  obtain ⟨δ, w795580⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  obtain ⟨K, hK0, w594884⟩ := w565458 G halg
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) := ⟨_, rfl⟩
  have w614570 : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨w160042, w671926⟩ : ∃ w160042 : ℝ, w160042 = K * (2 + 3 * w171972) + 1 := ⟨_, rfl⟩
  have w316850 : 0 < w160042 := by
    have := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 2 + 3 * w171972)
    linarith
  refine ⟨w056596 * w160042 * (c0 + 1) ^ 5 + (c0 + 1), by positivity, ?_⟩
  intro N Φ hN hΦ w469143 w140745 hiff hR x y hxy hG
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w721042 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (Φ.natDegree + G.natDegree) * max (N ^ 4) δ := ⟨_, rfl⟩
  have w914978 : (Polynomial.resultant Φ G).natDegree ≤ e := by
    rw [he]
    exact w921179 Φ G _ (fun i => (w140745 i).trans (le_max_left _ _))
      (fun i => (w795580 i).trans (le_max_right _ _))
  have hm : (Φ.natDegree : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast w469143
  have hE : (e : ℝ) ≤ c0 * ((N : ℝ) ^ 4) ^ 2 := by
    have hD : max (N ^ 4) δ ≤ N ^ 4 + δ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hD' : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 + δ := by exact_mod_cast hD
    have h1 : (e : ℝ) = ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ) := by
      rw [he]
      push_cast
      ring
    have w143865 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have w522544 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    have a1 : (Φ.natDegree : ℝ) + G.natDegree ≤ (1 + G.natDegree) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left w721042 w143865
      linarith
    have a2 : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (1 + δ) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left w721042 w522544
      linarith
    rw [h1, hc0]
    calc ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ)
        ≤ ((1 + G.natDegree) * (N : ℝ) ^ 4) * ((1 + δ) * (N : ℝ) ^ 4) :=
          mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity)
      _ = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) * ((N : ℝ) ^ 4) ^ 2 := by ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N : ℝ) ^ 4 *
      (K * (1 + ((e : ℝ) + 1) + w171972 * (((e : ℝ) + 1) + N + 1))) := ⟨_, rfl⟩
  have w055743 : 0 ≤ K * (1 + ((e : ℝ) + 1) + w171972 * (((e : ℝ) + 1) + N + 1)) := by
    apply mul_nonneg hK0
    have : 0 ≤ w171972 * (((e : ℝ) + 1) + N + 1) := mul_nonneg w221389.le (by positivity)
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by positivity) w055743
  have w107972 : ∀ a : ℕ, a ≤ e → IsAlgebraic ℚ ((Polynomial.resultant Φ G).eval (a : ℂ)) ∧
      w733392.v818239 ((Polynomial.resultant Φ G).eval (a : ℂ)) ≤ B := by
    intro a hae
    have ha : IsAlgebraic ℚ (a : ℂ) := (w885977 _).2 (natCast_mem _ a)
    have w350689 : w733392.v818239 (a : ℂ) ≤ (e : ℝ) + 1 := by
      have h1 := w765292 a
      have : (a : ℝ) ≤ e := by exact_mod_cast hae
      linarith
    have w587115 : Real.log (N : ℝ) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
      linarith
    have w432456 : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, w099071.w528275 N a z :=
      fun z hz => (hiff _ _).mp ((w040887 Φ hΦ _ _).mp hz)
    have w935463 : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ z :=
      fun z hz => w099071.C.w325111 N _ _ (w432456 z hz) ha
    have hfac : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ (evalEval (a : ℂ) z G) ∧
        w733392.v818239 (evalEval (a : ℂ) z G) ≤
          K * (1 + ((e : ℝ) + 1) + w171972 * (((e : ℝ) + 1) + N + 1)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := w594884 _ _ ha (w935463 z hz)
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
      have hz' := w775326 N _ _ (w432456 z hz) ha
      have w583709 : w733392.v818239 z ≤ w171972 * (((e : ℝ) + 1) + N + 1) :=
        hz'.trans (mul_le_mul_of_nonneg_left (by linarith) w221389.le)
      linarith
    rw [w807065 Φ G hΦ]
    have w072277 : ∀ w ∈ (Φ.map (evalRingHom (a : ℂ))).roots.map (fun z => evalEval (a : ℂ) z G),
        IsAlgebraic ℚ w := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).1
    refine ⟨(w885977 _).2 (multiset_prod_mem _ fun w hw => (w885977 w).1 (w072277 w hw)), ?_⟩
    refine (w946784 _ w072277).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _
      (K * (1 + ((e : ℝ) + 1) + w171972 * (((e : ℝ) + 1) + N + 1))) ?_).trans ?_
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).2
    · rw [Multiset.card_map, nsmul_eq_mul, hB]
      apply mul_le_mul_of_nonneg_right _ w055743
      have h1 := Polynomial.card_roots' (Φ.map (evalRingHom (a : ℂ)))
      rw [hΦ.natDegree_map] at h1
      have h2 : (Multiset.card (Φ.map (evalRingHom (a : ℂ))).roots : ℝ) ≤ Φ.natDegree := by
        exact_mod_cast h1
      linarith
  have w639332 := w161219 e (Polynomial.resultant Φ G) B w914978 w107972
  have hx0 : (Polynomial.resultant Φ G).eval x = 0 :=
    w559453 Φ G hΦ x y ((hiff x y).mpr hxy) hG
  have hx := w211692.w849443.w762799.w812595 _ hR (fun i => (w639332 i).1) x hx0
  obtain ⟨w910061, hbc⟩ : ∃ w910061 : ℝ, w910061 = w056596 * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2)) :=
    ⟨_, rfl⟩
  have w823810 : 0 ≤ Real.log ((e : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith)
  have w022212 : 0 ≤ w910061 := by
    rw [hbc]
    exact mul_nonneg (mul_nonneg w144644.le (by positivity)) (add_nonneg hB0 w823810)
  have hsum : ∑ i ∈ Finset.range ((Polynomial.resultant Φ G).natDegree + 1),
      w733392.v818239 ((Polynomial.resultant Φ G).coeff i) ≤ ((e : ℝ) + 1) * w910061 := by
    refine (Finset.sum_le_card_nsmul _ _ w910061 fun i _ => ?_).trans ?_
    · rw [hbc]; exact (w639332 i).2
    · rw [Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ w022212
      have : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast w914978
      push_cast
      linarith
  have w714531 : Real.log ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by
    have h1 : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast w914978
    rcases Nat.eq_zero_or_pos (Polynomial.resultant Φ G).natDegree with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Nat.cast_nonneg _
    · have := Real.log_le_sub_one_of_pos (by exact_mod_cast hpos :
        (0 : ℝ) < (Polynomial.resultant Φ G).natDegree)
      linarith
  have hxb : w733392.v818239 x ≤ ((e : ℝ) + 1) * w910061 + e := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 := ⟨_, rfl⟩
  have w315701 : (1 : ℝ) ≤ ((N : ℝ) ^ 4) ^ 2 := one_le_pow₀ w721042
  have w127002 : ((N : ℝ) ^ 4) ^ 2 ≤ Q := by
    rw [hQ]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have w042527 : 1 ≤ Q := w315701.trans w127002
  have w400209 : (e : ℝ) + 1 ≤ Q := by
    rw [hQ]
    have : (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 = c0 * ((N : ℝ) ^ 4) ^ 2 + ((N : ℝ) ^ 4) ^ 2 := by ring
    linarith
  have w970510 : (N : ℝ) ^ 4 ≤ Q := by
    have : (N : ℝ) ^ 4 ≤ ((N : ℝ) ^ 4) ^ 2 := le_self_pow₀ w721042 (by norm_num)
    linarith
  have w068227 : (N : ℝ) ≤ Q := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have w038899 : Q ≤ Q ^ 2 := le_self_pow₀ w042527 (by norm_num)
  have w898619 : B ≤ K * (2 + 3 * w171972) * Q ^ 2 := by
    rw [hB]
    have w674330 : 1 + ((e : ℝ) + 1) + w171972 * (((e : ℝ) + 1) + N + 1) ≤ (2 + 3 * w171972) * Q := by
      have : w171972 * (((e : ℝ) + 1) + N + 1) ≤ w171972 * (3 * Q) :=
        mul_le_mul_of_nonneg_left (by linarith) w221389.le
      have : (2 + 3 * w171972) * Q = 2 * Q + w171972 * (3 * Q) := by ring
      linarith
    have w399631 : K * (1 + ((e : ℝ) + 1) + w171972 * (((e : ℝ) + 1) + N + 1)) ≤ K * ((2 + 3 * w171972) * Q) :=
      mul_le_mul_of_nonneg_left w674330 hK0
    calc (N : ℝ) ^ 4 * (K * (1 + ((e : ℝ) + 1) + w171972 * (((e : ℝ) + 1) + N + 1)))
        ≤ Q * (K * ((2 + 3 * w171972) * Q)) := mul_le_mul w970510 w399631 w055743 (by linarith)
      _ = K * (2 + 3 * w171972) * Q ^ 2 := by ring
  have w119461 : Real.log ((e : ℝ) + 2) ≤ Q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 2)
    linarith
  have t1 : ((e : ℝ) + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) w400209 2
  have t2 : B + Real.log ((e : ℝ) + 2) ≤ w160042 * Q ^ 2 := by
    rw [w671926]
    have : (K * (2 + 3 * w171972) + 1) * Q ^ 2 = K * (2 + 3 * w171972) * Q ^ 2 + Q ^ 2 := by ring
    linarith
  have w927304 : w910061 ≤ w056596 * (Q ^ 2 * (w160042 * Q ^ 2)) := by
    rw [hbc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul t1 t2 (by positivity) (by positivity)) w144644.le
  have hfin : ((e : ℝ) + 1) * w910061 + e ≤ Q * (w056596 * (Q ^ 2 * (w160042 * Q ^ 2))) + Q := by
    have := mul_le_mul w400209 w927304 w022212 (by linarith)
    linarith
  have w543909 : Q * (w056596 * (Q ^ 2 * (w160042 * Q ^ 2))) = w056596 * w160042 * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 := by
    rw [hQ]
    ring
  have w909089 : Q ≤ (c0 + 1) * (N : ℝ) ^ 40 := by
    rw [hQ]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc ((N : ℝ) ^ 4) ^ 2 = (N : ℝ) ^ 8 := by ring
      _ ≤ (N : ℝ) ^ 40 := pow_le_pow_right₀ hN1 (by norm_num)
  rw [w543909] at hfin
  have : (w056596 * w160042 * (c0 + 1) ^ 5 + (c0 + 1)) * (N : ℝ) ^ 40 =
      w056596 * w160042 * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 + (c0 + 1) * (N : ℝ) ^ 40 := by ring
  linarith

end

end w211692.w849443.w859993

namespace w211692.w849443.w859993

open Polynomial w211692

noncomputable section

def w294026 {n k : ℕ} (a b : Fin n ⊕ Fin k) : Polynomial (Polynomial w099071.w340002) →+* w840895 n k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap w099071.w340002 (w840895 n k)) (MvPolynomial.X a)) (MvPolynomial.X b)

theorem w392619 {n k : ℕ} (a b : Fin n ⊕ Fin k) (P : Fin n ⊕ Fin k → ℂ)
    (Ψ : Polynomial (Polynomial w099071.w340002)) :
    MvPolynomial.aeval P (w294026 a b Ψ) = evalEval (P a) (P b) (w099071.C.w211169 w099071.w340002 Ψ) := by
  simp only [w099071.C.w211169, Polynomial.coe_mapRingHom]
  rw [w211692.w849443.w136443.w370234]
  have h := Polynomial.hom_eval₂ Ψ
    (Polynomial.eval₂RingHom (algebraMap w099071.w340002 (w840895 n k)) (MvPolynomial.X a))
    ((MvPolynomial.aeval P : w840895 n k →ₐ[w099071.w340002] ℂ) : w840895 n k →+* ℂ) (MvPolynomial.X b)
  simp only [RingHom.coe_coe] at h
  simp only [w294026, Polynomial.coe_eval₂RingHom]
  rw [h, MvPolynomial.aeval_X]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

theorem w752803 (G : Polynomial (Polynomial w099071.w340002)) (i j : ℕ) :
    IsAlgebraic ℚ (((w099071.C.w211169 w099071.w340002 G).coeff i).coeff j) := by
  simp only [w099071.C.w211169, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact w119897 _

theorem w948277 {n k : ℕ} (p : Ideal (w840895 n k)) (v : Fin n ⊕ Fin k) (w573381 : v ∉ w119097 p) :
    ∃ a : w099071.w340002, ∀ P ∈ w172572 p, P v = algebraMap w099071.w340002 ℂ a := by
  have hv' : ∃ a : w099071.w340002, (MvPolynomial.X v - MvPolynomial.C a : w840895 n k) ∈ p := by
    by_contra hc
    push_neg at hc
    exact w573381 hc
  obtain ⟨a, ha⟩ := hv'
  refine ⟨a, fun P hP => ?_⟩
  have h := w890401 p P hP _ ha
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  exact sub_eq_zero.mp h

theorem w898239 {n k : ℕ} (p : Ideal (w840895 n k)) (hp : w228761 p)
    (a b : Fin n ⊕ Fin k) (ha : a ∈ w119097 p) (hb : b ∈ w119097 p) :
    ∃ G : Polynomial (Polynomial w099071.w340002), Irreducible G ∧ G.natDegree ≠ 0 ∧ w294026 a b G ∈ p := by
  classical
  have hpr : p.IsPrime := hp.1
  have hI : (Ideal.comap (w294026 a b) p).IsPrime := Ideal.comap_isPrime _ _
  have w755456 : (MvPolynomial.X b : w840895 n k) ∉ p := by
    have hb' : ∀ c : w099071.w340002, (MvPolynomial.X b - MvPolynomial.C c : w840895 n k) ∉ p := hb
    simpa using hb' 0
  obtain ⟨w579066, w400965, hw0, hG⟩ := w211692.w849443.w136443.w962441 n k p hp a ha (MvPolynomial.X b) w755456
  have w000881 : w294026 a b (w252928 w579066 w400965) = Polynomial.aeval (MvPolynomial.X a : w840895 n k) w579066 -
      MvPolynomial.X b * evalEval (MvPolynomial.X a) (MvPolynomial.X b)
        (w400965.map (Polynomial.mapRingHom (algebraMap w099071.w340002 (w840895 n k)))) := by
    rw [w211692.w849443.w136443.w370234]
    simp [w294026, w252928, Polynomial.aeval_def]
  have hrel : w252928 w579066 w400965 ∈ Ideal.comap (w294026 a b) p := by
    rw [Ideal.mem_comap, w000881]
    exact hG
  have w713276 : w252928 w579066 w400965 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff 0) h0
    simp only [w252928, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_zero] at h1
    exact hw0 h1
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod w713276
  have w728137 : (UniqueFactorizationMonoid.factors (w252928 w579066 w400965)).prod ∈
      Ideal.comap (w294026 a b) p := by
    have e : (UniqueFactorizationMonoid.factors (w252928 w579066 w400965)).prod =
        w252928 w579066 w400965 * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [e]
    exact Ideal.mul_mem_right _ _ hrel
  obtain ⟨q, hq, w403134⟩ := (hI.multiset_prod_mem_iff_exists_mem _).1 w728137
  have w949155 := UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨q, w949155, ?_, w403134⟩
  intro hd
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC
    exact w949155.ne_zero hC
  have hmem : w294026 a b (Polynomial.C (q.coeff 0)) ∈ p := by
    rw [← hC]
    exact w403134
  have : w294026 a b (Polynomial.C (q.coeff 0)) = Polynomial.aeval (MvPolynomial.X a : w840895 n k) (q.coeff 0) := by
    simp [w294026, Polynomial.aeval_def]
  rw [this] at hmem
  exact w638655 p hpr a ha _ hc0 hmem

theorem w124324 (G Ψ : Polynomial (Polynomial w099071.w340002)) (hG : Irreducible G)
    (hd : G.natDegree ≠ 0) (hnd : ¬ G ∣ Ψ) :
    ∃ (u v : Polynomial (Polynomial w099071.w340002)) (w : Polynomial w099071.w340002), w ≠ 0 ∧
      G * u + Ψ * v = Polynomial.C w := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G Ψ le_rfl le_rfl (Or.inl hd)
  refine ⟨u, v, _, ?_, huv⟩
  intro h0
  have hinj := IsFractionRing.injective (Polynomial w099071.w340002) (FractionRing (Polynomial w099071.w340002))
  have hprim := hG.isPrimitive hd
  have w768943 : Irreducible (G.map (algebraMap (Polynomial w099071.w340002)
      (FractionRing (Polynomial w099071.w340002)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial w099071.w340002))).1 hG
  have w190266 : ¬ (G.map (algebraMap (Polynomial w099071.w340002) (FractionRing (Polynomial w099071.w340002)))) ∣
      (Ψ.map (algebraMap (Polynomial w099071.w340002) (FractionRing (Polynomial w099071.w340002)))) :=
    fun h => hnd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop := (w768943.coprime_iff_not_dvd).2 w190266
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map, h0, map_zero] at hres
  exact hres rfl

end

end w211692.w849443.w859993

namespace w211692.w849443.w859993

open Polynomial w211692

noncomputable section

theorem w026603 {n k : ℕ} (p : Ideal (w840895 n k)) (w432234 : w488770 p) (i i' : Fin n)
    (hii : i ≠ i') (G : Polynomial (Polynomial w099071.w340002)) (hG : Irreducible G) (hd : G.natDegree ≠ 0)
    (w268925 : w294026 (Sum.inl i) (Sum.inl i') G ∈ p) (N : ℕ) (hN : 1 ≤ N)
    (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ w099071.w528275 N x y) :
    Polynomial.resultant Φ (w099071.C.w211169 w099071.w340002 G) ≠ 0 := by
  intro h0
  obtain ⟨q, Ψ, hΨ⟩ := w099071.C.w345289 N hN
  obtain ⟨Q, hQ, w398051⟩ := w432234.2.1 i i' N hii
  have hj : ∃ j, evalEval (Q (Sum.inl i)) (Q (Sum.inl i')) (w099071.C.w211169 w099071.w340002 (Ψ j)) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact w398051 ((hΨ _ _).2 hc)
  obtain ⟨j, hj⟩ := hj
  have hnd : ¬ G ∣ Ψ j := by
    rintro ⟨c, hc⟩
    apply hj
    rw [← w392619, hc, map_mul, map_mul, w890401 p Q hQ _ w268925, zero_mul]
  obtain ⟨u, v, w, hw, huv⟩ := w124324 G (Ψ j) hG hd hnd
  have w264725 : ∀ a : ℂ, (w.map (algebraMap w099071.w340002 ℂ)).eval a = 0 := by
    intro a
    obtain ⟨y, h1, h2⟩ := w982543 Φ _ hΦ h0 a
    have hψ := (hΨ a y).mp ((hiff a y).mp h1) j
    have h3 : evalEval a y (w099071.C.w211169 w099071.w340002 (G * u + Ψ j * v)) =
        evalEval a y (w099071.C.w211169 w099071.w340002 (Polynomial.C w)) := by rw [huv]
    rw [map_add, map_mul, map_mul, evalEval_add, evalEval_mul, evalEval_mul, h2, hψ, zero_mul,
      zero_mul, add_zero] at h3
    have h4 : evalEval a y (w099071.C.w211169 w099071.w340002 (Polynomial.C w)) =
        (w.map (algebraMap w099071.w340002 ℂ)).eval a := by
      simp [w099071.C.w211169, Polynomial.evalEval_C]
    rw [← h4, ← h3]
  have hw0 : w.map (algebraMap w099071.w340002 ℂ) = 0 :=
    Polynomial.funext (fun a => by rw [w264725 a, eval_zero])
  exact hw ((Polynomial.map_eq_zero_iff (algebraMap w099071.w340002 ℂ).injective).mp hw0)

theorem w130553 {N : ℕ} {x y : ℂ} (h : w099071.w528275 N x y) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h (w099071.w684496 x y)
  · exact h0

theorem w981725 (N : ℕ) (hN : 1 ≤ N) (h0 : ℝ) (w767044 : 0 ≤ h0) :
    h0 + Real.log (N : ℝ) + 1 ≤ (h0 + 2) * (N : ℝ) ^ 40 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w463900 : Real.log (N : ℝ) ≤ N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    linarith
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 40 := le_self_pow₀ hN1 (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 40 := one_le_pow₀ hN1
  have := le_mul_of_one_le_right w767044 h1
  linarith

theorem w622666 (h2 : v342601) {n k : ℕ} (p : Ideal (w840895 n k)) (hp : w228761 p) (w432234 : w488770 p)
    (i i' : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ w172572 p, ∀ N : ℕ, w099071.v667774 N (w029248 P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ w119097 p ∧
        w733392.v818239 (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨w171972, w221389, w775326⟩ := h2
  by_cases hii : i = i'
  · subst hii
    by_cases hi : Sum.inl i ∈ w119097 p
    · have w779249 : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) =
          w099071.C.w211169 w099071.w340002 (Polynomial.X - Polynomial.C Polynomial.X) := by
        simp [w099071.C.w211169]
      obtain ⟨C, hC, w036682⟩ := w548890 w171972 w221389 w775326
        (Polynomial.X - Polynomial.C Polynomial.X) (by rw [w779249]; exact w752803 _)
      refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
      obtain ⟨w245098, hN2⟩ := hrel
      have w193780 := hN2 rfl
      obtain ⟨m, Φ, hm, w295639, w795580, w639332, hiff⟩ :=
        w211692.w849443.w463198.w944428 N (by omega)
      exact w036682 N Φ (by omega) w295639 (w795580.trans hm) (fun j => (w639332 j).trans hm) hiff
        (w439418 N w193780 Φ w295639 hiff) _ _ w245098
        (by simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X, w029248, sub_self])
    · obtain ⟨a, ha⟩ := w948277 p _ hi
      refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
      exfalso
      obtain ⟨w245098, hN2⟩ := hrel
      have hx : w029248 P i = algebraMap w099071.w340002 ℂ a := ha P hP
      rw [hx] at w245098
      have w672386 : w099071.w974330 (algebraMap w099071.w340002 ℂ a) := (w099071.J.w128835 _).2 ⟨N, hN2 rfl, w245098⟩
      obtain ⟨P', hP', w713276⟩ := w432234.1 i _ w672386
      exact w713276 (ha P' hP')
  · by_cases hi : Sum.inl i ∈ w119097 p
    · by_cases hi' : Sum.inl i' ∈ w119097 p
      · obtain ⟨G, hG, hd, w268925⟩ := w898239 p hp _ _ hi hi'
        obtain ⟨C, hC, w036682⟩ := w548890 w171972 w221389 w775326 (w099071.C.w211169 w099071.w340002 G) (w752803 G)
        refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨w245098, -⟩ := hrel
        have hN := w130553 w245098
        obtain ⟨m, Φ, hm, w295639, w795580, w639332, hiff⟩ := w211692.w849443.w463198.w944428 N hN
        have w137131 : evalEval (P (Sum.inl i)) (P (Sum.inl i')) (w099071.C.w211169 w099071.w340002 G) = 0 := by
          rw [← w392619]
          exact w890401 p P hP _ w268925
        exact w036682 N Φ hN w295639 (w795580.trans hm) (fun j => (w639332 j).trans hm) hiff
          (w026603 p w432234 i i' hii G hG hd w268925 N hN Φ w295639 hiff) _ _ w245098 w137131
      · obtain ⟨a', ha'⟩ := w948277 p _ hi'
        have h0 := w211692.w849443.w762799.w663510 _ (w119897 a')
        refine ⟨w171972 * (w733392.v818239 (algebraMap w099071.w340002 ℂ a') + 2), mul_pos w221389 (by linarith),
          fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨w245098, -⟩ := hrel
        have hN := w130553 w245098
        have hsym := w099071.J.w744148 N _ _ w245098
        have hx : w029248 P i' = algebraMap w099071.w340002 ℂ a' := ha' P hP
        rw [hx] at hsym
        have hb := w775326 N _ _ hsym (w119897 a')
        have hl := w981725 N hN _ h0
        calc w733392.v818239 (P (Sum.inl i)) ≤
            w171972 * (w733392.v818239 (algebraMap w099071.w340002 ℂ a') + Real.log (N : ℝ) + 1) := hb
          _ ≤ w171972 * ((w733392.v818239 (algebraMap w099071.w340002 ℂ a') + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl w221389.le
          _ = w171972 * (w733392.v818239 (algebraMap w099071.w340002 ℂ a') + 2) * (N : ℝ) ^ 40 := by ring
    · obtain ⟨a, ha⟩ := w948277 p _ hi
      by_cases hi' : Sum.inl i' ∈ w119097 p
      · have h0 := w211692.w849443.w762799.w663510 _ (w119897 a)
        refine ⟨w171972 * (w733392.v818239 (algebraMap w099071.w340002 ℂ a) + 2), mul_pos w221389 (by linarith),
          fun P hP N hrel => ⟨i', Or.inr rfl, hi', ?_⟩⟩
        obtain ⟨w245098, -⟩ := hrel
        have hN := w130553 w245098
        have hx : w029248 P i = algebraMap w099071.w340002 ℂ a := ha P hP
        rw [hx] at w245098
        have hb := w775326 N _ _ w245098 (w119897 a)
        have hl := w981725 N hN _ h0
        calc w733392.v818239 (P (Sum.inl i')) ≤
            w171972 * (w733392.v818239 (algebraMap w099071.w340002 ℂ a) + Real.log (N : ℝ) + 1) := hb
          _ ≤ w171972 * ((w733392.v818239 (algebraMap w099071.w340002 ℂ a) + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl w221389.le
          _ = w171972 * (w733392.v818239 (algebraMap w099071.w340002 ℂ a) + 2) * (N : ℝ) ^ 40 := by ring
      · obtain ⟨a', ha'⟩ := w948277 p _ hi'
        refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
        exfalso
        obtain ⟨w245098, -⟩ := hrel
        obtain ⟨Q, hQ, w398051⟩ := w432234.2.1 i i' N hii
        apply w398051
        have e1 : Q (Sum.inl i) = P (Sum.inl i) := (ha Q hQ).trans (ha P hP).symm
        have e2 : Q (Sum.inl i') = P (Sum.inl i') := (ha' Q hQ).trans (ha' P hP).symm
        rw [e1, e2]
        exact w245098

theorem w943943 (h2 : v342601) : w211692.w849443.w478572 := by
  intro n k p hp w432234
  classical
  choose C hC hb using fun ii : Fin n × Fin n => w622666 h2 p hp w432234 ii.1 ii.2
  have hS : 0 ≤ ∑ ii, C ii := Finset.sum_nonneg fun ii _ => (hC ii).le
  refine ⟨∑ ii, C ii + 1, by linarith, fun P hP i i' N hrel => ?_⟩
  obtain ⟨v, w573381, w851038, hh⟩ := hb (i, i') P hP N hrel
  refine ⟨v, w573381, w851038, hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have := Finset.single_le_sum (f := C) (fun ii _ => (hC ii).le) (Finset.mem_univ (i, i'))
  linarith

end

end w211692.w849443.w859993

namespace w211692.w849443.w859993

theorem w372373 : w211692.w849443.w478572 := w943943 w211692.w849443.w429102

end w211692.w849443.w859993

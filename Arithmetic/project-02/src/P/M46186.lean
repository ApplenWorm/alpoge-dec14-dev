import P.M14858
import P.M44677

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

namespace w806278

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem w808305 (hN : w241710 Ω V V b) (μ : V → ℝ≥0) {m : ℕ} (φ y : Fin m → V) (hφ : w430315 b μ φ)
    (hy : ∀ i, y i ∈ Submodule.span Ω (Set.range φ)) (M : Matrix (Fin m) (Fin m) Ω) :
    w907786 Ω μ (fun i => ∑ j, M i j • y j) = b M.det * w907786 Ω μ y := by
  choose Y hY using fun i => w430315.v361618 (e := φ) (y i) (hy i)
  have h1 : y = fun i => ∑ k, Matrix.of Y i k • φ k := funext fun i => by rw [hY i]; rfl
  have h2 : (fun i => ∑ j, M i j • y j) = fun i => ∑ k, (M * Matrix.of Y) i k • φ k := by
    funext i
    rw [h1]
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h2, hN.w267048 μ m φ (M * Matrix.of Y) hφ, h1, hN.w267048 μ m φ (Matrix.of Y) hφ, Matrix.det_mul, map_mul]

theorem w775045 (μ μ' : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (W : Submodule Ω V) (hy : ∀ i, y i ∈ W)
    (h : ∀ v ∈ W, μ v ≤ μ' v) : w907786 Ω μ y ≤ w907786 Ω μ' y := by
  unfold w907786
  refine ciInf_mono (OrderBot.bddBelow _) fun g => Finset.prod_le_prod' fun i _ => ?_
  exact h _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j))

theorem w951844 (μ : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (h : ∀ i, μ (y i) ≤ 1) : w907786 Ω μ y ≤ 1 := by
  unfold w907786
  refine (ciInf_le (OrderBot.bddBelow _) 1).trans ?_
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.prod_le_one' fun i _ => h i

end w806278

theorem w310910 : w950603 := by
  intro hA hB L Ω F _ _ _ _ _ _ t hb hg C b r q c w437290
  obtain ⟨-, w923684, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨hu, ⟨w, w627839, w815067⟩, -⟩ := (hA.mean L Ω t hb).w405995 C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, w299637] at w815067; linarith
  have hN := hA.norm Ω F F b.1
  have hon : w430315 b.1 (C.ν 2 b) fun i => c i • q i := w437290.on
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 : C.ν 2 b (c i • q i) = 1 := hon.apply i
    rw [h, zero_smul, hon.v558892] at h1
    exact zero_ne_one h1
  have w255358 : ∀ i, q i ∈ C.X.R 2 0 := fun i => w437290.span ▸ Submodule.subset_span ⟨i, rfl⟩
  have w671154 : Submodule.span Ω (Set.range fun i => c i • q i) = C.X.R 2 0 := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (w255358 i)
    · rw [← w437290.span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have h1 : q i = (c i)⁻¹ • (c i • q i) := by rw [smul_smul, inv_mul_cancel₀ (hc0 i), one_smul]
      rw [SetLike.mem_coe, h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hr : finrank Ω (C.X.R 2 0) = r := by
    rw [← w671154, finrank_span_eq_card hon.v548843, Fintype.card_fin]
  subst hr
  obtain ⟨r'', f, w596599, w716853⟩ := w923684.1 b
  have w240091 : r'' = finrank Ω (C.X.R 2 0) := by
    rw [← w596599, finrank_span_eq_card w716853.v548843, Fintype.card_fin]
  subst w240091
  set e := fun i => c i • q i with he
  set k := fun i => if w553964 (b.1 (c i)) = 0 then (1 : Ω) else w with hk
  have w532320 : ∀ i, k i ≠ 0 := fun i => by
    simp only [hk]; split_ifs; exacts [one_ne_zero, hw0]
  have w844260 : ∀ i, k i ∈ C.N.1 := fun i => by
    simp only [hk]; split_ifs; exacts [C.N.1.one_mem, w627839]
  set d := fun i => k i * (c i)⁻¹ with hd
  have w579870 : ∀ i, d i ≠ 0 := fun i => mul_ne_zero (w532320 i) (inv_ne_zero (hc0 i))
  set q' := fun i => d i • e i with hq'
  have w402867 : ∀ i, q' i = k i • q i := fun i => by
    show (k i * (c i)⁻¹) • (c i • q i) = k i • q i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one]
  have w193654 : ∀ i, e i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have w155299 : ∀ i, q' i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.smul_mem _ _ (w193654 i)
  have w195490 : ∀ i, q' i ∈ C.X.R 2 0 := fun i => w671154 ▸ w155299 i
  have w604528 : ∀ i, q' i ∈ Submodule.span Ω (Set.range f) := fun i => by rw [w596599]; exact w195490 i
  have hbc : ∀ i, b.1 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hc0 i)
  have w712295 : ∀ i, b.1 (d i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (w579870 i)
  have w066682 : ∀ i, w553964 (b.1 (d i)) = (if w553964 (b.1 (c i)) = 0 then 0 else b.v791575 C.N) - w553964 (b.1 (c i)) := by
    intro i
    have w051119 : b.1 (k i) ≠ 0 := (Valuation.ne_zero_iff _).2 (w532320 i)
    show w553964 (b.1 (k i * (c i)⁻¹)) = _
    rw [map_mul, map_inv₀, w309752 w051119 (inv_ne_zero (hbc i)), w012748]
    simp only [hk]
    split_ifs
    · rw [map_one, w094607]; ring
    · rw [w815067]; ring
  have w701440 : ∀ i, 0 ≤ w553964 (b.1 (d i)) := fun i => by
    rw [w066682]; have h1 := w437290.size i
    split_ifs with h
    · rw [h]; simp
    · linarith [h1.2]
  have w676610 : ∀ i, b.1 (d i) ≤ 1 := fun i => by
    have h := w701440 i
    simp only [w553964, neg_nonneg] at h
    exact_mod_cast (Real.log_nonpos_iff (by positivity)).1 h
  have w441161 : ∀ i, C.hat 2 b (q' i) ≤ 1 := by
    intro i
    have hA' : q' i ∈ {q | q ∈ C.X.R 2 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν 2 b q ≤ 1} := by
      refine ⟨w195490 i, fun γ => ?_, ?_⟩
      · have hfix : γ (k i) = k i := γ.commutes ⟨k i, w844260 i⟩
        rw [w402867, Algebra.smul_def, map_mul, C.w144029, hfix, w437290.inv γ i]
      · rw [show q' i = d i • e i from rfl, hon.smul (d i) (w193654 i), hon.apply i, mul_one]
        exact w676610 i
    unfold v861911.hat v386819
    exact csInf_le (OrderBot.bddBelow _) ⟨1, fun _ => 1, fun _ => q' i, fun _ => hA', fun _ => by simp,
      by simp⟩
  choose A hA2 using fun i =>
    w430315.v361618 (e := e) (v929462 (C.X.R 2 0) i) (by rw [w671154]; exact w936693 _ i)
  set M : Matrix (Fin (finrank Ω (C.X.R 2 0))) (Fin (finrank Ω (C.X.R 2 0))) Ω :=
    fun i j => A i j * (d j)⁻¹ with w357003
  have hbase : v929462 (C.X.R 2 0) = fun i => ∑ j, M i j • q' j := by
    funext i
    rw [hA2 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    show A i j • e j = (A i j * (d j)⁻¹) • (d j • e j)
    rw [smul_smul (A i j * (d j)⁻¹), mul_assoc, inv_mul_cancel₀ (w579870 j), mul_one]
  have w008990 : w907786 Ω (C.ν 2 b) q' = ∏ i, b.1 (d i) := by
    have h1 : q' = fun i => ∑ j, Matrix.diagonal d i j • e j := by
      funext i
      show d i • e i = _
      simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, hN.w267048 _ _ e _ hon, Matrix.det_diagonal, map_prod]
  have hpos : 0 < w907786 Ω (C.ν 2 b) q' := by
    rw [w008990]; exact Finset.prod_pos fun i _ => pos_iff_ne_zero.2 (w712295 i)
  have hmono := w806278.w775045 (C.ν 2 b) (C.hat 2 b) q' (C.X.R 2 0) w195490 fun v w573381 => (hle b v w573381).1
  have w842435 : 0 < w907786 Ω (C.hat 2 b) q' := lt_of_lt_of_le hpos hmono
  have w399561 : w907786 Ω (C.hat 2 b) q' ≤ 1 := w806278.w951844 _ q' w441161
  have hcard : (0 : ℝ) ≤ ((univ.filter fun j => w553964 (b.1 (c j)) ≠ 0).card : ℝ) * b.v791575 C.N :=
    mul_nonneg (Nat.cast_nonneg _) hu.le
  unfold drop
  rw [hbase, w806278.w808305 hN (C.ν 2 b) e q' hon w155299 M, w806278.w808305 hN (C.hat 2 b) f q' w716853 w604528 M]
  by_cases hM : b.1 M.det = 0
  · rw [hM, zero_mul, zero_mul, sub_self]; exact hcard
  rw [w309752 hM hpos.ne', w309752 hM w842435.ne']
  have h1 : 0 ≤ w553964 (w907786 Ω (C.hat 2 b) q') := by
    have := w599189 w842435 w399561; rwa [w094607] at this
  have h2 : w553964 (w907786 Ω (C.ν 2 b) q') ≤ ((univ.filter fun j => w553964 (b.1 (c j)) ≠ 0).card : ℝ) * b.v791575 C.N := by
    rw [w008990, w158415 _ _ fun i _ => w712295 i]
    calc ∑ i, w553964 (b.1 (d i)) ≤ ∑ i, (if w553964 (b.1 (c i)) = 0 then 0 else b.v791575 C.N) :=
          Finset.sum_le_sum fun i _ => by rw [w066682]; linarith [(w437290.size i).1]
      _ = ∑ i ∈ univ.filter fun j => w553964 (b.1 (c j)) ≠ 0, b.v791575 C.N := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : w553964 (b.1 (c i)) = 0 <;> simp [h]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

end w439130.w902588.w526801

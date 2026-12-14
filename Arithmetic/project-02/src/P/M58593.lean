import P.M26430
import P.M44677
import P.M15710

noncomputable section

namespace w439130.w902588.w738769

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν ν' : V → ℝ≥0}

theorem w204038 {n : ℕ}
    (ih : ∀ e f : Fin n → V, w430315 b ν e → w430315 b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        w430315 b ν E ∧ w430315 b ν' fun i => C i • E i)
    (e f : Fin (n + 1) → V) (g : Fin (n + 1) → Fin (n + 1) → Ω) (he : w430315 b ν e) (hf : w430315 b ν' f)
    (hfg : ∀ i, f i = ∑ j, g i j • e j) (hmax : ∀ i j, b (g i j) ≤ b (g 0 0)) (h0 : g 0 0 ≠ 0) :
    ∃ (E : Fin (n + 1) → V) (C : Fin (n + 1) → Ω),
      Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        w430315 b ν E ∧ w430315 b ν' fun i => C i • E i := by
  have w055743 : 0 < b (g 0 0) := (Valuation.pos_iff b).mpr h0
  have hq : ∀ i j, b (g i j / g 0 0) ≤ 1 := fun i j => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i j) w055743.le
  have w681963 : w430315 b ν (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) = e := Fin.cons_self_tail e
    rwa [h1]
  have hf' : w430315 b ν' (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) = f := Fin.cons_self_tail f
    rwa [h1]
  set u := e 0 + ∑ j : Fin n, (g 0 j.succ / g 0 0) • e j.succ with w428303
  have w857782 := w430315.w187155 w681963 (t := fun j : Fin n => g 0 j.succ / g 0 0) fun j => hq 0 j.succ
  have w944431 := w430315.w013048 hf' (t := fun i : Fin n => -(g i.succ 0 / g 0 0)) fun i => by
    rw [Valuation.map_neg]; exact hq i.succ 0
  set fs : Fin n → V := fun i => f i.succ + -(g i.succ 0 / g 0 0) • f 0 with w365379
  set w410163 : Fin n → V := fun j => e j.succ with w308756
  have hu : g 0 0 • u = f 0 := by
    rw [hfg 0, Fin.sum_univ_succ, w428303, smul_add, Finset.smul_sum]
    simp only [smul_smul, mul_div_cancel₀ _ h0]
  have hmem : ∀ i, fs i ∈ Submodule.span Ω (Set.range w410163) := by
    intro i
    have hc : g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0) = 0 := by
      rw [smul_smul, ← add_smul, neg_mul, div_mul_cancel₀ _ h0, add_neg_cancel, zero_smul]
    have hsum : ∀ c : Fin n → Ω, ∑ j : Fin n, c j • e j.succ ∈ Submodule.span Ω (Set.range w410163) := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx : fs i = (g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0)) +
        (∑ j : Fin n, g i.succ j.succ • e j.succ + -(g i.succ 0 / g 0 0) • ∑ j : Fin n, g 0 j.succ • e j.succ) := by
      rw [w365379]
      simp only
      rw [hfg, hfg, Fin.sum_univ_succ, Fin.sum_univ_succ, smul_add]
      abel
    rw [hx, hc, zero_add]
    exact Submodule.add_mem _ (hsum _) (Submodule.smul_mem _ _ (hsum _))
  have w162504 : w430315 b ν w410163 := w430315.v440542 w681963
  have w596599 : w430315 b ν' fs := w430315.v440542 w944431
  have w477261 : Submodule.span Ω (Set.range fs) = Submodule.span Ω (Set.range w410163) :=
    w235188 w596599.v548843 w162504.v548843 hmem
  obtain ⟨E', C', w402145, w304634, w113790⟩ := ih w410163 fs w162504 w596599 w477261
  have w782158 : w430315 b ν (Fin.cons u E' : Fin (n + 1) → V) := w430315.w482572 w857782 w304634 w402145
  have hCE : (fun i => (Fin.cons (g 0 0) C' : Fin (n + 1) → Ω) i • (Fin.cons u E' : Fin (n + 1) → V) i) =
      Fin.cons (f 0) fun i => C' i • E' i := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hu
    · simp
  refine ⟨Fin.cons u E', Fin.cons (g 0 0) C', ?_, w782158, ?_⟩
  · refine w235188 w782158.v548843 he.v548843 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
    · simp only [Fin.cons_succ]
      have h1 : E' i ∈ Submodule.span Ω (Set.range w410163) := w402145 ▸ Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.span_mono (Set.range_comp_subset_range Fin.succ e) h1
  · rw [hCE]
    refine w430315.w482572 (x := fs) w944431 w113790 ?_
    refine w235188 w113790.v548843 w596599.v548843 fun i => ?_
    rw [w477261, ← w402145]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem w181075 (n : ℕ) :
    ∀ e f : Fin n → V, w430315 b ν e → w430315 b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        w430315 b ν E ∧ w430315 b ν' fun i => C i • E i := by
  induction n with
  | zero =>
    intro e f he hf _
    refine ⟨e, fun _ => 0, rfl, he, ?_⟩
    have h1 : (fun i : Fin 0 => (0 : Ω) • e i) = f := funext fun i => i.elim0
    rw [h1]
    exact hf
  | succ n ih =>
    intro e f he hf hs
    have hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg using fun i => w430315.v361618 (f i) (hmem i)
    obtain ⟨⟨k, l⟩, -, w794563⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin (n + 1) × Fin (n + 1) => b (g p.1 p.2)) Finset.univ_nonempty
    have h0 : g k l ≠ 0 := by
      intro h
      have hz : ∀ j, g 0 j = 0 := fun j => (Valuation.zero_iff b).mp
        (le_antisymm ((w794563 (0, j) (Finset.mem_univ _)).trans (by rw [h, Valuation.map_zero])) (by positivity))
      have h1 := hf.apply 0
      rw [hg 0] at h1
      simp only [hz, zero_smul, Finset.sum_const_zero] at h1
      rw [hf.v558892] at h1
      exact zero_ne_one h1
    let σ := Equiv.swap (0 : Fin (n + 1)) k
    let τ := Equiv.swap (0 : Fin (n + 1)) l
    have hrange : Set.range (e ∘ τ) = Set.range e := τ.surjective.range_comp e
    obtain ⟨E, C, hE, w782158, w422018⟩ := w204038 ih (e ∘ τ) (f ∘ σ) (fun i j => g (σ i) (τ j))
      (w430315.v986267 he τ) (w430315.v986267 hf σ)
      (fun i => by
        simp only [Function.comp_apply]
        rw [hg (σ i)]
        exact (Equiv.sum_comp τ fun j => g (σ i) j • e j).symm)
      (fun i j => by
        simp only [σ, τ, Equiv.swap_apply_left]
        exact w794563 (σ i, τ j) (Finset.mem_univ _))
      (by simpa [σ, τ] using h0)
    exact ⟨E, C, hE.trans (by rw [hrange]), w782158, w422018⟩

theorem w745129 {r : ℕ} {W : Submodule Ω V} {E : Fin r → V} {C : Fin r → Ω} (w884262 : w426322)
    (hE : Submodule.span Ω (Set.range E) = W) (w782158 : w430315 b ν E) (w422018 : w430315 b ν' fun i => C i • E i) :
    drop ν ν' W = ∑ i, w553964 (b (C i)) := by
  have : FiniteDimensional Ω W := v885827.v245173 ⟨r, E, hE, w782158⟩
  have w819175 : ∀ i, C i ≠ 0 := by
    intro i hi
    have h1 := w422018.apply i
    simp only [hi, zero_smul] at h1
    rw [w422018.v558892] at h1
    exact zero_ne_one h1
  let τ := finCongr (v885827.v596929 w782158 hE)
  have w745764 : Submodule.span Ω (Set.range (E ∘ τ)) = W := by
    rw [τ.surjective.range_comp E, hE]
  have hm : ∀ i, v929462 W i ∈ Submodule.span Ω (Set.range (E ∘ τ)) := fun i => by
    rw [w745764]; exact w936693 W i
  choose G' hG using fun i => w430315.v361618 (v929462 W i) (hm i)
  let G : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := G'
  have hv1 : w907786 Ω ν (v929462 W) = b G.det := by
    rw [show v929462 W = fun i => ∑ j, G i j • (E ∘ τ) j from funext hG]
    exact w884262 Ω V b ν _ (E ∘ τ) G (w430315.v986267 w782158 τ)
  let D : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := Matrix.diagonal fun j => (C (τ j))⁻¹
  have w291978 : w907786 Ω ν' (v929462 W) = b (G * D).det := by
    have h1 : v929462 W = fun i => ∑ j, (G * D) i j • ((fun i => C i • E i) ∘ τ) j := by
      funext i
      rw [hG i]
      refine Finset.sum_congr rfl fun j _ => ?_
      show G' i j • E (τ j) = (G * Matrix.diagonal fun j => (C (τ j))⁻¹) i j • (C (τ j) • E (τ j))
      rw [smul_smul, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (w819175 _), mul_one]
    rw [h1]
    exact w884262 Ω V b ν' _ ((fun i => C i • E i) ∘ τ) (G * D) (w430315.v986267 w422018 τ)
  have w736210 : G.det ≠ 0 := by
    intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    refine hw0 (funext (Fintype.linearIndependent_iff.mp (w621096 W).1 w ?_))
    simp_rw [hG, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hw j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
    rw [hj, zero_smul]
  have hbG : b G.det ≠ 0 := (Valuation.ne_zero_iff b).mpr w736210
  have hP : ∀ j ∈ Finset.univ, b (C (τ j))⁻¹ ≠ 0 := fun j _ =>
    (Valuation.ne_zero_iff b).mpr (inv_ne_zero (w819175 _))
  unfold drop
  rw [hv1, w291978, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, w309752 hbG
    (Finset.prod_ne_zero_iff.mpr hP), w158415 _ _ hP]
  simp only [map_inv₀, w012748, Finset.sum_neg_distrib, sub_add_cancel_left, neg_neg]
  exact Equiv.sum_comp τ fun i => w553964 (b (C i))

end w738769

open w738769 in
theorem w386744 : w876451 := by
  intro _ w884262 Ω V _ _ _ b ν ν' W hν hν'
  obtain ⟨r, e, w162504, w100582⟩ := hν
  obtain ⟨r', f, w596599, w583939⟩ := hν'
  obtain rfl : r' = r := (v885827.v596929 w583939 w596599).symm.trans (v885827.v596929 w100582 w162504)
  obtain ⟨E, C, hE, w782158, w422018⟩ := w181075 r' e f w100582 w583939 (w596599.trans w162504.symm)
  exact ⟨r', E, C, hE.trans w162504, w782158, w422018, w745129 w884262 (hE.trans w162504) w782158 w422018⟩

end w439130.w902588

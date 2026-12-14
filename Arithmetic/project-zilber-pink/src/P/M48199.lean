module
public import P.M64431
public import P.M24752
public import P.M01645
public import P.M70446
public import P.M53678

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466

theorem v052466.w943466 (ω : v052466) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {B K : ℝ}
    (hK : 0 < K) (hB : ∑ P ∈ ω.S, ω.w P * f P ≤ B) : ω.w953472 (B / K) fun P => f P ≤ K := by
  unfold v052466.w953472
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun P => ω.w P * f P / K) fun P _ => ?_).trans ?_
  · by_cases h : f P ≤ K
    · simp only [h, not_true_eq_false, if_false]
      exact div_nonneg (mul_nonneg (ω.nonneg P) (hf P)) hK.le
    · simp only [h, not_false_eq_true, if_true]
      rw [le_div_iff₀ hK]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le (ω.nonneg P)
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hB hK.le

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w644756 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → w131897 → ZMod (q α)}
    (hX : w369767 fun o α => X α o) (α : σ) : w369767 (X α) := by
  exact (w834876.mp hX).1 α

theorem w177933 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → w131897 → ZMod (q α)}
    (hX : w369767 fun o α => X α o) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ E : σ → w131897 → ZMod m, w369767 (fun o α => E α o) ∧
      ∀ α, v780494 (fun o => E α o ≠ w398963 m (w136914 (X α)) o) ≤ (m : ℝ) / q α := by
  have w512847 : Loc (fun _ : w131897 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : w131897 => ()) := by
    refine ⟨hX.1, w512847, fun c z => ?_⟩
    cases z
    simp [v780494]
  obtain ⟨E, Q, w089491, -, hpr⟩ := w327327 hX w512847 hind hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have w766263 : v527728 (fun (x : (α : σ) → ZMod m × Fin (q α / m)) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod m × Fin (q α / m) // (fun α => (x α).1) = c} ≃
          ((α : σ) → Fin (q α / m)) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact w089491.comp w766263
  · refine le_trans ?_ (hpr α)
    unfold v780494
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    simp only [w398963, w136914] at heq ⊢
    rw [heq]
    push_cast
    simp

theorem Cone.w881905 (p n : ℕ) [Fact p.Prime] {A B : ℕ → ℝ → ℝ≥0} (hA : ∀ m μ, A m μ ≤ 1)
    (hB : ∀ m μ, B m μ ≤ 1) : Cone.w521941 p n A B ≤ n * Real.log p := by
  unfold Cone.w521941
  have w463900 : (w099946 p).real Set.univ = Real.log p := by
    have h := w357961.w080701.w910652.w134305 (p := p)
    have h1 : (w099946 p) Set.univ = ((w099946 p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    have w159769 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    rw [Measure.real, h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp [w159769]
  have hfin : IsFiniteMeasure (w099946 p) := by
    constructor
    have h := w357961.w080701.w910652.w134305 (p := p)
    have h1 : (w099946 p) Set.univ = ((w099946 p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    rw [h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have w220495 : ∀ i, w629832 p (w883580.v036057 p (A i)) (w883580.v036057 p (B i)) ≤ Real.log p := fun i => by
    unfold w629832
    have hle : ∀ μ, ((w883580.v036057 p (A i) μ : ℝ) - w883580.v036057 p (B i) μ) ^ 2 ≤ 1 := fun μ => by
      have ha : (w883580.v036057 p (A i) μ : ℝ) ≤ 1 := by
        unfold w883580.v036057; by_cases hm : μ ∈ w357961.w560388.v383305 p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hA i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have hb : (w883580.v036057 p (B i) μ : ℝ) ≤ 1 := by
        unfold w883580.v036057; by_cases hm : μ ∈ w357961.w560388.v383305 p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hB i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have ha0 : (0 : ℝ) ≤ w883580.v036057 p (A i) μ := NNReal.coe_nonneg _
      have w055743 : (0 : ℝ) ≤ w883580.v036057 p (B i) μ := NNReal.coe_nonneg _
      nlinarith
    by_cases hint : Integrable (fun μ => ((w883580.v036057 p (A i) μ : ℝ) - w883580.v036057 p (B i) μ) ^ 2) (w099946 p)
    · calc ∫ μ, ((w883580.v036057 p (A i) μ : ℝ) - w883580.v036057 p (B i) μ) ^ 2 ∂w099946 p ≤ ∫ _μ, (1 : ℝ) ∂w099946 p :=
            integral_mono hint (integrable_const 1) hle
        _ = Real.log p := by rw [integral_const, smul_eq_mul, mul_one, w463900]
    · rw [integral_undef hint]
      exact Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  calc ∑ i ∈ Finset.range n, w629832 p (w883580.v036057 p (A i)) (w883580.v036057 p (B i)) ≤ ∑ _i ∈ Finset.range n, Real.log p :=
        Finset.sum_le_sum fun i _ => w220495 i
    _ = n * Real.log p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem w178017.w210545 (w : w178017) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α)) (hB : ∀ α, w849085 n (B α))
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    dist (w.v896483 P n A E) (w.v896483 P n B E) ^ 2 = ∑ α, Cone.w521941 (P : ℕ) n (A α) (B α) := by
  have w266278 : ∀ C : σ → ℕ → ℝ → ℝ≥0, w.v896483 P n C E =
      (w.core P).v133105 (Cone.v896483 (w.sys P hP) n C fun o α => E α o) := fun C => by
    unfold w178017.v896483 Cone.v896483
    simp only [w178017.v439092, dif_pos hP]
    exact (w357961.w080701.w910652.w297091 _ _ _ _).symm
  rw [w266278 A, w266278 B, (w.core P).w188693.dist_eq]
  exact Cone.w908778 (w.sys P hP) hA hB hE

end w883580

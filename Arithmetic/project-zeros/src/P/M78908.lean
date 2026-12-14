module

public import P.M41141
public import P.M89815
public import P.M29024
public import P.M51629

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w590948
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857 w920300.v795985

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem w343356 (hf : w533285 p n ϖ f) {μ : ℝ} (h : 0 < f μ) :
    μ ∈ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
  by_contra hμ
  have := hf.w695988 μ hμ
  omega

theorem w506690 (hf : w533285 p n ϖ f) (g : Fin (m + 1) → ℝ → ℝ≥0) (hg : ∀ i, Measurable (g i))
    (B : ℝ≥0) (hB : ∀ i μ, 0 < f μ → g i μ ≤ B) :
    w192414 n (fun i j μ => if j < f μ then g i μ else 0) := by
  intro i
  refine ⟨fun j => ?_, ⟨B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact Measurable.ite (hf.measurable MeasurableSet.of_discrete) (hg i) measurable_const
  · dsimp only
    split_ifs with h
    · exact hB i μ (by omega)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    dsimp only
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem w510778 (hf : w533285 p n ϖ f) : w192414 n (w313887 r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold w313887
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold w313887
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold w313887
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem w538664 : w948984 p (w313887 r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold w313887
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold w313887
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem w874514 : w192414 n (0 : w228079 m) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

def w994824 (m : ℕ) (F : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 + x.2 < F then (m - (m - (x.1 + x.2)) - x.1, x.2 + x.1 - (m - (m - (x.1 + x.2)) - x.1)) else x

theorem w666810 (m n F : ℕ) (hF : F ≤ n) (c : ℕ → ℝ) :
    ∑ i : Fin (m + 1), ∑ j ∈ Finset.range n,
      (if (i : ℕ) + j < F then c ((i : ℕ) + j) * (((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) - 2 * ((i : ℕ) : ℝ)) else 0) = 0 := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n,
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0)) (m + 1)]
  rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range n) (fun i j =>
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0))]
  refine Finset.sum_involution (fun x _ => w994824 m F x) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [w994824, if_pos h, e1]
      rw [Nat.cast_sub (by omega : i ≤ m - (m - (i + j)))]
      ring
    · simp only [w994824, if_neg h, add_zero]
  · rintro ⟨i, j⟩ hx w713276
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · simp only [w994824, if_pos h]
      intro heq
      apply w713276
      have hi : m - (m - (i + j)) - i = i := (Prod.mk.injEq _ _ _ _ ▸ heq).1
      simp only [if_pos h]
      have : ((m - (m - (i + j)) : ℕ) : ℝ) = 2 * (i : ℝ) := by
        have : m - (m - (i + j)) = 2 * i := by omega
        rw [this]; push_cast; ring
      rw [this, sub_self, mul_zero]
    · simp only [if_neg h] at w713276
      exact absurd rfl w713276
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    unfold w994824
    split_ifs with h
    · simp only
      constructor <;> omega
    · exact hx
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    unfold w994824
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [if_pos h, e1]
      ext <;> simp only <;> omega
    · simp only [if_neg h]

theorem w196528 : MeasurableSet (v383305 p) := w883580.Cone.w196528

theorem w796850 {a b : ℝ → ℝ≥0} (ha : Measurable a) (hb : Measurable b)
    (hA : ∃ B : ℝ≥0, ∀ μ, w883580.v036057 p a μ ≤ B) (hB : ∃ B : ℝ≥0, ∀ μ, w883580.v036057 p b μ ≤ B) :
    Integrable (fun μ => (w883580.v036057 p a μ : ℝ) * (w883580.v036057 p b μ : ℝ)) (w099946 p) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hm : Measurable fun μ => w883580.v036057 p a μ * w883580.v036057 p b μ :=
    (show Measurable (w883580.v036057 p a) from ha.indicator w196528).mul
      (show Measurable (w883580.v036057 p b) from hb.indicator w196528)
  have := w883580.Cone.w307353.v893965.w814450 (p := p) hm ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa using this

theorem w190036 {g : ℝ → ℝ≥0} (h : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : ∃ B : ℝ≥0, ∀ μ, w883580.v036057 p g μ ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun μ => ?_⟩
  unfold w883580.v036057 Set.indicator
  split_ifs
  · exact hB μ
  · exact zero_le

theorem w326148 (hW : w883580.w356041) : ∃ B : ℝ≥0, ∀ μ, w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := by
  refine ⟨p, fun μ => ?_⟩
  unfold w883580.v036057 Set.indicator
  split_ifs with h
  · have h' := w883580.Cone.w150995 hW h
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [h'.1])]
    push_cast; exact h'.2.le
  · exact zero_le

theorem w548508 {a : w228079 m} (ha : w192414 n a) (i : Fin (m + 1)) (j : ℕ) :
    ∃ B : ℝ≥0, ∀ μ, w883580.v036057 p (a i j) μ ≤ B := by
  obtain ⟨B, hB⟩ := (ha i).2.1
  exact w190036 ⟨B, fun μ => hB j μ⟩

theorem w550313 {a b : w228079 m} (ha : w192414 n a) (hb : w192414 n b) :
    Integrable (fun μ => ∑ i, ∑ j ∈ Finset.range n, (w883580.v036057 p (a i j) μ : ℝ) * (w883580.v036057 p (b i j) μ : ℝ))
      (w099946 p) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    w796850 ((ha i).1 j) ((hb i).1 j) (w548508 ha i j) (w548508 hb i j)

theorem w971665 {a b : w228079 m} (ha : w192414 n a) (hb : w192414 n b) :
    w183652 p n a b =
      ∫ μ, ∑ i, ∑ j ∈ Finset.range n, (w883580.v036057 p (a i j) μ : ℝ) * (w883580.v036057 p (b i j) μ : ℝ) ∂w099946 p := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    w796850 ((ha i).1 j) ((hb i).1 j) (w548508 ha i j) (w548508 hb i j)]
  unfold w183652 w883580.Cone.v376252
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    w796850 ((ha i).1 j) ((hb i).1 j) (w548508 ha i j) (w548508 hb i j)]
  rfl

theorem w289728 (hW : w883580.w356041) {a : w228079 m} (ha : w192414 n a) :
    w852782 p n a = ∫ μ, 2 * ∑ i, w920300.w047857.w687699 m i * ∑ j ∈ Finset.range n,
      (w883580.v036057 p (a i j) μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ) ∂w099946 p := by
  have hI : ∀ i j, Integrable (fun μ => (w883580.v036057 p (a i j) μ : ℝ) *
      (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (w099946 p) := fun i j =>
    w796850 ((ha i).1 j) measurable_id.real_toNNReal (w548508 ha i j) (w326148 hW)
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => hI i j).const_mul _]
  unfold w852782
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hI i j]
  rfl

theorem w605790 (a b : w228079 m) : w362081 p n a b = w183652 p n (a ∘ Fin.rev) b := by
  unfold w362081 w183652
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Function.comp, Fin.rev_rev]

theorem w122849 {A B C D E : ℝ → ℝ} (hA : Integrable A (w099946 p)) (hB : Integrable B (w099946 p))
    (hC : Integrable C (w099946 p)) (hD : Integrable D (w099946 p)) (hE : Integrable E (w099946 p)) (c : ℝ)
    (h : ∀ x, A x + A x + B x + C x - D x - c * E x = 0) :
    (∫ x, A x ∂w099946 p) + (∫ x, A x ∂w099946 p) + (∫ x, B x ∂w099946 p) + (∫ x, C x ∂w099946 p)
      - (∫ x, D x ∂w099946 p) = c * ∫ x, E x ∂w099946 p := by
  have h0 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂w099946 p = 0 := by
    simp only [h, integral_zero]
  have e1 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂w099946 p =
      (∫ x, (A x + A x + B x + C x - D x) ∂w099946 p) - ∫ x, c * E x ∂w099946 p :=
    integral_sub (((hA.add hA).add hB).add hC |>.sub hD) (hE.const_mul c)
  have e2 : ∫ x, (A x + A x + B x + C x - D x) ∂w099946 p =
      (∫ x, (A x + A x + B x + C x) ∂w099946 p) - ∫ x, D x ∂w099946 p :=
    integral_sub (((hA.add hA).add hB).add hC) hD
  have w694113 : ∫ x, (A x + A x + B x + C x) ∂w099946 p = (∫ x, (A x + A x + B x) ∂w099946 p) + ∫ x, C x ∂w099946 p :=
    integral_add ((hA.add hA).add hB) hC
  have w033666 : ∫ x, (A x + A x + B x) ∂w099946 p = (∫ x, (A x + A x) ∂w099946 p) + ∫ x, B x ∂w099946 p :=
    integral_add (hA.add hA) hB
  have w574061 : ∫ x, (A x + A x) ∂w099946 p = (∫ x, A x ∂w099946 p) + ∫ x, A x ∂w099946 p := integral_add hA hA
  have w727708 : ∫ x, c * E x ∂w099946 p = c * ∫ x, E x ∂w099946 p := integral_const_mul c _
  linarith

theorem w815863 (b : w228079 m) : w362081 p n (0 : w228079 m) b = 0 := by
  simp [w362081, w183652, w883580.Cone.v376252, w025060, w883580.v036057]

theorem w840288 (hW : w883580.w356041) {a : w228079 m} (ha : w192414 n a) :
    Integrable (fun μ => 2 * ∑ i, w920300.w047857.w687699 m i * ∑ j ∈ Finset.range n,
      (w883580.v036057 p (a i j) μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (w099946 p) :=
  (integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
    w796850 ((ha i).1 j) measurable_id.real_toNNReal (w548508 ha i j) (w326148 hW)).const_mul _).const_mul 2

end w920300.w590948

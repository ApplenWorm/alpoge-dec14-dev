module

public import P.M91939
public import P.M05955
public import P.M84783

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

namespace w564474

theorem w657754 (r : ℕ) : ∑ i : Fin (r + 1), w047857.w687699 r i = 0 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have h2 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) (r + 1)
  unfold w047857.w687699
  rw [Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 := key (r + 1)
  push_cast at h3 ⊢
  linear_combination (-1 / 2 : ℝ) * h3

theorem w282611 {r : ℕ} (i : Fin (r + 1)) : |w047857.w687699 r i| ≤ r / 2 := by
  unfold w047857.w687699
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith


theorem w794888 (f g : ℝ → ℝ≥0) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p g) = ∫ μ in v383305 p, (f μ : ℝ) * g μ ∂w099946 p := by
  unfold w025060 w883580.v036057
  rw [← integral_indicator w883580.Cone.w166123.w016541]
  congr 1
  funext μ
  by_cases h : μ ∈ v383305 p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem w328425 {ι : Type} (s : Finset ι) (ρ : ι → ℝ) (hρ : ∑ i ∈ s, ρ i = 0) {A a g M D : ℝ} (hg : 0 ≤ g)
    (w998494 : g = 0 ∨ g ≤ 2 * M - 3 * a - D) :
    ∑ i ∈ s, (A + g * ρ i) ^ 2 ≤
      ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) := by
  have hS : 0 ≤ ∑ i ∈ s, ρ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) -
      ∑ i ∈ s, (A + g * ρ i) ^ 2 = (2 * M - 3 * a - D - g) * (A * ∑ i ∈ s, ρ i + g * ∑ i ∈ s, ρ i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hρ, mul_zero, zero_add] at key
  rcases w998494 with h0 | hle
  · subst h0
    simp only [zero_mul, add_zero] at key ⊢
    nlinarith [key]
  · have : 0 ≤ (2 * M - 3 * a - D - g) * (g * ∑ i ∈ s, ρ i ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg hg hS)
    linarith

theorem w238010 {ι κ : Type} (N : Finset κ) (s : Finset ι) (Y w279962 : κ → ι → ℝ) (K : ι → ℝ) :
    ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, w279962 v i * K i) = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + w279962 v i) := by
  calc ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, w279962 v i * K i)
      = ∑ v ∈ N, ∑ i ∈ s, (Y v i + w279962 v i) * K i := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i ∈ s, ∑ v ∈ N, (Y v i + w279962 v i) * K i := Finset.sum_comm
    _ = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + w279962 v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring

theorem w911096 {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (e c : ℕ) :
    min a (e * μ) - c * μ ≤ min a (((e - c : ℕ) : ℝ) * μ) := by
  rcases le_total c e with hce | hce
  · rw [Nat.cast_sub hce]
    rcases le_total a ((e - c) * μ) with h | h
    · rw [min_eq_left h]
      have := min_le_left a (e * μ)
      have : 0 ≤ (c : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ
      linarith
    · rw [min_eq_right h]
      have := min_le_right a (e * μ)
      nlinarith
  · rw [Nat.sub_eq_zero_of_le hce, Nat.cast_zero, zero_mul, min_eq_right ha]
    have h1 := min_le_right a (e * μ)
    have h2 : (e : ℝ) * μ ≤ c * μ := mul_le_mul_of_nonneg_right (by exact_mod_cast hce) hμ
    linarith

theorem w143779 (L : w325693 p n) {B : Set ℝ} (hB : w129042 L B) {r : ℕ} {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (w163256 : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) (j : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 ≤
      ∑ v ∈ N, (∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) *
            (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) +
          ∑ i : Fin (r + 1), (w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) *
            (w130026 r L.a L.c L.w675108 B e i j μ : ℝ)) -
        δ * ∑ i : Fin (r + 1), 2 * w687699 r i * ((w130026 r L.a L.c L.w675108 B e i j μ : ℝ) * μ) := by
  have hμ1 : 1 < μ := by
    have : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    exact this.1
  have hμ0 : 0 < μ := by linarith
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  by_cases hU : μ ∈ w861882 L.a B e ∧ j < L.w675108
  · obtain ⟨w568057, hj⟩ := hU
    have w109544 : μ ∈ B := w568057.1.1
    have w409406 : μ ∉ w118222 L.a := w568057.1.2
    have w494636 : |(L.a : ℝ) - e * μ| < μ / 3 := w568057.2
    have w373281 : μ < 0.76 * L.a := by
      have : ¬ (0.76 * (L.a : ℝ) ≤ μ) := w409406
      linarith
    have hb : (L.b j μ : ℝ) = 1 := by
      rw [hB.2 j μ w409406, if_pos ⟨hj, w109544⟩]
      rfl
    set A : ℝ := 3 * L.a * ((L.c j μ : ℝ) + r / 2) with w688148
    set g : ℝ := w778375 L.a e μ with w854973
    have hg0 : 0 ≤ g := le_max_left _ _
    have w304165 : g ≤ μ := by
      refine max_le hμ0.le ?_
      have := abs_nonneg ((L.a : ℝ) - e * μ)
      linarith
    have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have w794563 : ∀ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) = A + g * w687699 r i := by
      intro i
      simp only [w130026, Set.indicator_of_mem w568057, if_pos hj]
      rw [Real.coe_toNNReal]
      have hi := (abs_le.1 (w282611 (r := r) i))
      have h1 : -(g * (r / 2)) ≤ g * w687699 r i := by nlinarith
      have h2 : g * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (0 : ℝ) ≤ 3 * L.a * L.c j μ := by positivity
      nlinarith
    have hm : ∀ v, (v633381 L.a (w861882 L.a B e) (e - c v) μ : ℝ) = min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) := by
      intro v
      simp only [v633381, Set.indicator_of_mem w568057]
      rw [Real.coe_toNNReal]
      exact le_min ha (mul_nonneg (Nat.cast_nonneg _) hμ0.le)
    have w542088 : ∀ v, v633381 L.a (w861882 L.a B e) (e - c v) μ ≤ L.a := by
      intro v
      rw [← NNReal.coe_le_coe, hm v]
      exact min_le_left _ _
    set m : OnePoint (ZMod p) → ℝ := fun v => min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) with w403475
    have hy : ∀ v (i : Fin (r + 1)), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) = (r - i : ℝ) * m v := by
      intro v i
      simp only [w915658, NNReal.coe_mul, NNReal.coe_natCast, hm v, hb, mul_one]
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 i.2)]
    have hy0 : ∀ v (i : Fin (r + 1)), (w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) =
        (i : ℝ) * (L.a - m v) + L.a * L.c j μ := by
      intro v i
      simp only [w713380, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub (w542088 v), hm v, hb,
        mul_one, Fin.val_rev]
      have : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by have := i.2; omega
      rw [this]
    have w497699 : ∀ i : Fin (r + 1), ∑ v ∈ N, ((w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) +
        (w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ)) =
          A - 3 * L.a * w687699 r i + 2 * w687699 r i * ∑ v ∈ N, m v := by
      intro i
      simp only [hy, hy0]
      have e1 : ∀ v ∈ N, (r - i : ℝ) * m v + ((i : ℝ) * (L.a - m v) + L.a * L.c j μ) =
          (r - 2 * i : ℝ) * m v + ((i : ℝ) * L.a + L.a * L.c j μ) := fun v _ => by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hN, nsmul_eq_mul]
      simp only [w688148, w047857.w687699]
      push_cast
      ring
    rw [w238010]
    simp only [w497699, w794563]
    have hδ : (δ : ℝ) * ∑ i : Fin (r + 1), 2 * w687699 r i * ((A + g * w687699 r i) * μ) =
        (2 * δ * μ) * ∑ i : Fin (r + 1), w687699 r i * (A + g * w687699 r i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hδ]
    have hρ : ∑ i : Fin (r + 1), w687699 r i = 0 := w657754 r
    have hsq : ∀ i : Fin (r + 1), (A + g * w687699 r i) * (A - 3 * L.a * w687699 r i + 2 * w687699 r i * ∑ v ∈ N, m v) =
        (A + g * w687699 r i) * (A - 3 * L.a * w687699 r i + 2 * w687699 r i * ∑ v ∈ N, m v) := fun i => rfl
    refine w564474.w328425 Finset.univ (w687699 r) hρ hg0 ?_
    by_cases hpos : μ - 3 * |(L.a : ℝ) - e * μ| ≤ 0
    · left
      exact max_eq_left hpos
    · right
      push_neg at hpos
      have w566702 : g = μ - 3 * |(L.a : ℝ) - e * μ| := max_eq_right hpos.le
      have hM : 3 * min (L.a : ℝ) (e * μ) - μ * ∑ v ∈ N, (c v : ℝ) ≤ ∑ v ∈ N, m v := by
        have h1 : ∑ v ∈ N, (min (L.a : ℝ) (e * μ) - c v * μ) ≤ ∑ v ∈ N, m v :=
          Finset.sum_le_sum fun v _ => w911096 ha hμ0.le e (c v)
        rw [Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, ← Finset.sum_mul] at h1
        push_cast at h1
        linarith
      have w467287 : 2 * ((∑ v ∈ N, (c v : ℝ)) + δ) ≤ 3 * e - 1 := by
        have h1 : 2 * (∑ v ∈ N, c v + δ) ≤ 3 * e - 1 :=
          le_trans (Nat.mul_le_mul_left 2 w163256) (Nat.mul_div_le (3 * e - 1) 2)
        have he1 : 1 ≤ 3 * e := by obtain ⟨k, hk⟩ := he; omega
        have h2 : ((2 * (∑ v ∈ N, c v + δ) : ℕ) : ℝ) ≤ ((3 * e - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub he1] at h2
        linarith
      have w159613 : 2 * min (L.a : ℝ) (e * μ) = L.a + e * μ - |(L.a : ℝ) - e * μ| := by
        rcases le_total (L.a : ℝ) (e * μ) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]
          ring
      nlinarith
  · have hz : ∀ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) = 0 := by
      intro i
      simp only [w130026]
      by_cases h1 : μ ∈ w861882 L.a B e
      · rw [Set.indicator_of_mem h1, if_neg (fun hj => hU ⟨h1, hj⟩)]
        rfl
      · rw [Set.indicator_of_notMem h1]
        rfl
    simp [hz]

theorem w629550 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {w201609 w217210 : ℝ}
    (hCf : ∀ μ ∈ v383305 p, (f μ : ℝ) ≤ w201609) (w376090 : ∀ μ ∈ v383305 p, (g μ : ℝ) ≤ w217210) :
    Integrable (fun μ => (f μ : ℝ) * g μ) ((w099946 p).restrict (v383305 p)) :=
  w883580.Cone.w166123.w246944 (hf.coe_nnreal_real.mul hg.coe_nnreal_real) (w201609 * w217210)
    fun μ hμ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hCf μ hμ) (w376090 μ hμ) (NNReal.coe_nonneg _) (le_trans (NNReal.coe_nonneg _) (hCf μ hμ))

theorem w943931 {r : ℕ} (a b : w228079 r) (ha : ∀ i j, Measurable (a i j)) (hb : ∀ i j, Measurable (b i j))
    (w775492 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ v383305 p, (a i j μ : ℝ) ≤ C) (w155199 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ v383305 p, (b i j μ : ℝ) ≤ C) :
    w183652 p n a b = ∑ j ∈ Finset.range n, ∫ μ in v383305 p, ∑ i : Fin (r + 1), (a i j μ : ℝ) * b i j μ ∂w099946 p := by
  unfold w183652 w883580.Cone.v376252
  simp only [w794888]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun i _ => ?_]
  obtain ⟨w757551, w610927⟩ := w775492 i j
  obtain ⟨Cb, w717026⟩ := w155199 i j
  exact w629550 (ha i j) (hb i j) w610927 w717026

theorem w418294 {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) : MeasurableSet (w861882 a B e) := by
  unfold w861882 w118222
  refine (hB.diff (measurableSet_le measurable_const measurable_id)).inter ?_
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem w355041 (L : w325693 p n) {B : Set ℝ} (hB : MeasurableSet B) (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    Measurable (w130026 r L.a L.c L.w675108 B e i j) := by
  have hc := L.w510227.1 j
  unfold w130026
  refine Measurable.indicator ?_ (w418294 hB e)
  by_cases hj : j < L.w675108
  · simp only [if_pos hj]
    unfold w778375
    fun_prop
  · simp only [if_neg hj]
    exact measurable_const

theorem w166283 (L : w325693 p n) {B : Set ℝ} (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    ∃ C : ℝ, ∀ μ ∈ v383305 p, (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ≤ C := by
  obtain ⟨-, ⟨w708367, hBc⟩, -, -⟩ := L.w510227
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨3 * L.a * (w708367 + r / 2) + p * (r / 2), fun μ hμ => ?_⟩
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hr : (0 : ℝ) ≤ r / 2 := by positivity
  have hB0 : (0 : ℝ) ≤ w708367 := NNReal.coe_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have w819175 : 0 ≤ 3 * (L.a : ℝ) * (w708367 + r / 2) + p * (r / 2) := by positivity
  unfold w130026
  by_cases hU : μ ∈ w861882 L.a B e
  · rw [Set.indicator_of_mem hU]
    by_cases hj : j < L.w675108
    · rw [if_pos hj, Real.coe_toNNReal']
      refine max_le ?_ w819175
      have hc : (L.c j μ : ℝ) ≤ w708367 := by exact_mod_cast hBc j μ
      have hg0 : 0 ≤ w778375 L.a e μ := le_max_left _ _
      have w304165 : w778375 L.a e μ ≤ p := by
        refine max_le hp0 ?_
        have := abs_nonneg ((L.a : ℝ) - e * μ)
        linarith [hμ'.2]
      have hρ := (abs_le.1 (w282611 (r := r) i)).2
      have h1 : w778375 L.a e μ * w687699 r i ≤ p * (r / 2) := by
        calc w778375 L.a e μ * w687699 r i ≤ w778375 L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
          _ ≤ p * (r / 2) := mul_le_mul_of_nonneg_right w304165 hr
      have h2 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (w708367 + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · rw [if_neg hj]
      exact w819175
  · rw [Set.indicator_of_notMem hU]
    exact w819175

end w564474

end w920300.w651662

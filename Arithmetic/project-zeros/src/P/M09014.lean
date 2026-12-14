module

public import P.M09839
public import P.M03453
public import P.M94009
public import P.M71805
public import P.M05742
public import P.M58749
public import P.M55048
public import P.M10284
public import P.M96020
public import P.M58306

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v468098.w137839.w383917
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.v468098.w137839

namespace w618038

theorem w901780 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 m a) (hmn : m ≤ n) : w849085 n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun k hk => ha.2.2.2 k (hmn.trans hk)⟩

def w818079 (h η : ℝ) (r : ℕ) (k₀ : ℤ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if j < r then (w851890 h η k₀).indicator (fun _ => Real.toNNReal (10 * η)) μ else 0

theorem w474143 (h η : ℝ) (k₀ : ℤ) : MeasurableSet (w851890 h η k₀) := by
  have : w851890 h η k₀ = Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (w517947 η * η)) := by
    ext μ; rfl
  rw [this]
  exact measurableSet_Ioc

theorem w126111 (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : w849085 n (w818079 h η r k₀) := by
  refine ⟨fun j => ?_, ⟨Real.toNNReal (10 * η), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w818079
    split_ifs
    · exact (measurable_const.indicator (w474143 h η k₀))
    · exact measurable_const
  · unfold w818079
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => by positivity) μ
    · positivity
  · unfold w818079
    by_cases h1 : j + 1 < r
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold w818079
    rw [if_neg (by omega)]
    rfl

theorem w825364 (p : ℕ) [Fact p.Prime] {h η Θ : ℝ} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hΘ : Real.exp (-(k₀ * η)) ≤ Θ) (w650868 : 1 ≤ Θ) :
    (w099946 p).real (w851890 h η k₀) ≤ Real.log 2 + η + Real.log Θ := by
  set A := h * Real.exp (k₀ * η) with hA
  set B := h * Real.exp (w517947 η * η) with hB
  have w671926 : 0 < A := by positivity
  have w423507 : 0 < Θ := lt_of_lt_of_le (Real.exp_pos _) hΘ
  have w268732 : -(k₀ * η) ≤ Real.log Θ := by
    have := Real.log_le_log (Real.exp_pos _) hΘ
    rwa [Real.log_exp] at this
  have hk : (w517947 η : ℝ) * η < Real.log 2 + η := by
    have h1 : (w517947 η : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    exact h2
  have hsub : w851890 h η k₀ ⊆ Set.Icc A B := fun μ hμ => ⟨hμ.1.le, hμ.2⟩
  have hfin : w099946 p (Set.Icc A B) ≠ ⊤ := measure_ne_top _ _
  have hmono : (w099946 p).real (w851890 h η k₀) ≤ (w099946 p).real (Set.Icc A B) :=
    measureReal_mono hsub hfin
  by_cases hAB : A ≤ B
  · have hI := w883580.w720855.w127977 p w671926 hAB
    have w463900 : Real.log (B / A) = (w517947 η : ℝ) * η - k₀ * η := by
      rw [hA, hB, mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    have hr : (w099946 p).real (Set.Icc A B) ≤ Real.log (B / A) := by
      have hnn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div w671926).2 hAB)
      rw [measureReal_def]
      calc ((w099946 p) (Set.Icc A B)).toReal ≤ (ENNReal.ofReal (Real.log (B / A))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        _ = Real.log (B / A) := ENNReal.toReal_ofReal hnn
    linarith
  · push_neg at hAB
    have hempty : w851890 h η k₀ = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hμ
      have := lt_of_lt_of_le hμ.1 hμ.2
      linarith
    rw [hempty, measureReal_empty]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ Real.log Θ := Real.log_nonneg w650868
    linarith

theorem w661937 (p : ℕ) [Fact p.Prime] {n : ℕ} (a : ℕ → ℝ → ℝ≥0) {h η : ℝ} {r : ℕ} {k₀ : ℤ}
    (hη : 0 < η) (hrn : r ≤ n) :
    w883580.Cone.w521941 p n (a + w818079 h η r k₀) a ≤ r * ((10 * η) ^ 2 * (w099946 p).real (w851890 h η k₀)) := by
  unfold w883580.Cone.w521941
  have w220495 : ∀ m ∈ Finset.range n, w357961.w560388.w629832 p (w883580.v036057 p ((a + w818079 h η r k₀) m)) (w883580.v036057 p (a m)) ≤
      if m < r then (10 * η) ^ 2 * (w099946 p).real (w851890 h η k₀) else 0 := by
    intro m _
    set c : ℝ := if m < r then (10 * η) ^ 2 else 0 with hc
    have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> positivity
    have w167635 : ∀ μ, (((w883580.v036057 p ((a + w818079 h η r k₀) m)) μ : ℝ) - (w883580.v036057 p (a m)) μ) ^ 2 ≤
        (w851890 h η k₀).indicator (fun _ => c) μ := by
      intro μ
      by_cases w743437 : μ ∈ w357961.w560388.v383305 p
      · have e1 : w883580.v036057 p ((a + w818079 h η r k₀) m) μ = a m μ + w818079 h η r k₀ m μ := by
          simp [w883580.v036057, Set.indicator_apply, w743437]
        have e2 : w883580.v036057 p (a m) μ = a m μ := by simp [w883580.v036057, Set.indicator_apply, w743437]
        rw [e1, e2]
        push_cast
        rw [add_sub_cancel_left]
        by_cases hw : μ ∈ w851890 h η k₀
        · by_cases hm : m < r
          · simp [w818079, hm, hw, Set.indicator_apply, hc, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 10 * η)]
          · simp [w818079, hm, hw, Set.indicator_apply, hc]
        · simp [w818079, hw, Set.indicator_apply]
      · have e1 : w883580.v036057 p ((a + w818079 h η r k₀) m) μ = 0 := by simp [w883580.v036057, Set.indicator_apply, w743437]
        have e2 : w883580.v036057 p (a m) μ = 0 := by simp [w883580.v036057, Set.indicator_apply, w743437]
        rw [e1, e2]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => hc0) μ
    unfold w357961.w560388.w629832
    have hint : Integrable (fun μ => (w851890 h η k₀).indicator (fun _ => c) μ) (w099946 p) :=
      (integrable_const c).indicator (w474143 h η k₀)
    have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall w167635)
    rw [integral_indicator_const _ (w474143 h η k₀), smul_eq_mul] at hle
    refine hle.trans ?_
    rw [hc]
    split_ifs
    · rw [mul_comm]
    · simp
  calc ∑ m ∈ Finset.range n, w357961.w560388.w629832 p (w883580.v036057 p ((a + w818079 h η r k₀) m)) (w883580.v036057 p (a m)) ≤
        ∑ m ∈ Finset.range n, (if m < r then (10 * η) ^ 2 * (w099946 p).real (w851890 h η k₀) else 0) :=
        Finset.sum_le_sum w220495
    _ = r * ((10 * η) ^ 2 * (w099946 p).real (w851890 h η k₀)) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range n).filter (fun m => m < r) = Finset.range r := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end w618038

open w618038 in
theorem w335605 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∀ E : w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      dist ((((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ •
          v173046.w720366 (w := w) P sc.n (fun _ : Unit => w835683 h η β r k₀ i) E (some 0))
        (v173046.w720366 (w := w) P sc.n (fun _ : Unit => fun l => (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l).w321324 h η) E
          (some 0)) ≤
        10 * η * Real.sqrt (r * Θ * (w021946 β r + 1)) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc hN hR P _ i E hE
  have hh := hN.h_pos
  have hη := hN.w890138
  have hβ := hN.w751549
  have hr1 := hN.w879364
  have w918889 : η ≤ 1 / 2000 := by have := hN.w551512; have := hN.w496059; linarith
  have w103363 : η ≤ 1 / 50 := by linarith
  have w758833 : 20 ≤ Θ := by
    have h1 : 20 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith [hN.w496059]
    linarith [hR.w146718]
  have hrn : r ≤ sc.n := hR.r_le
  have w596486 : 0 ≤ 10 * η * Real.sqrt (r * Θ * (w021946 β r + 1)) := by positivity
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · have h0 : ∀ a : Unit → w228079 (w021946 β r), v173046.w720366 (w := w) P sc.n a E (some 0) = 0 := by
      intro a; unfold v173046.w720366; simp only [h7, ↓reduceDIte]
    rw [h0, h0]
    change w225675 _ ≤ _
    rw [w903466.w889675]
    have : w225675 (0 : (w.core P).W'.M.F) = 0 := dist_self _
    rw [this, mul_zero]
    exact w596486
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7 with hS
  set Z : w131897 → Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o l => E o ((), l) with w508491
  have w512847 : w369767 Z :=
    w063112.w523873 hE (Equiv.arrowCongr (Equiv.punitProd (Fin (w021946 β r + 1))) (Equiv.refl _))
  have hT : ∀ a : w228079 (w021946 β r), v173046.w720366 (w := w) P sc.n (fun _ : Unit => a) E (some 0) =
      w497057 S sc.n a Z (some 0) := by
    intro a
    unfold v173046.w720366
    simp only [h7, ↓reduceDIte]
    simp [w381257, w360789, hS, w508491]
  set s : w228079 (w021946 β r) := fun l => (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l).w321324 h η with hs
  set b : w228079 (w021946 β r) := fun _ => w818079 h η r k₀ with hb
  have w941848 : w192414 sc.n s := fun l => w901780 (w920300.w502244.w763012.w489515 _
    (w425524 hN i (Nat.lt_succ_iff.1 l.isLt)) hh hη w103363).1 hrn
  have w108647 : w192414 sc.n b := fun _ => w126111 h η k₀ hrn
  have w898292 : w192414 sc.n (s + b) := fun l => w883580.w043370.w390647 (w941848 l) (w108647 l)
  have hρ : (0 : ℝ) < (w288658 β r : ℝ) := by
    unfold w288658; exact_mod_cast (by omega : 0 < w021946 β r + 2 * r)
  have w846707 : (0 : ℝ) < w841399 h * w288658 β r := by unfold w841399; positivity
  set w823203 : ℝ≥0 := ((3 : ℕ) : ℝ≥0) * w714283 h β r with w000344
  have w507184 : (w823203 : ℝ) = 3 * (w841399 h * w288658 β r) := by
    rw [w000344, NNReal.coe_mul, w714283, Real.coe_toNNReal _ w846707.le]; push_cast; ring
  have w089129 : w823203 ≠ 0 := by
    intro h0
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
    simp only [w507184, NNReal.coe_zero] at this
    linarith
  have hm : w835683 h η β r k₀ i = w823203 • (s + b) := by
    have w492195 : 0 ≤ 3 * w841399 h * (w288658 β r : ℝ) := by nlinarith [w846707]
    have w086367 : 0 ≤ 30 * w841399 h * (w288658 β r : ℝ) * η := by have := mul_pos w846707 hη; nlinarith
    have w525085 : 0 ≤ 10 * η := by linarith
    funext l j μ
    apply NNReal.eq
    by_cases hj : j < r <;> by_cases hw : μ ∈ w851890 h η k₀ <;>
      simp [w835683, hs, hb, w818079, hj, hw, Set.indicator_apply, w507184, max_eq_left w492195, max_eq_left w086367,
        max_eq_left w525085] <;> first | ring1 | exact Or.inl (by ring) | exact Or.inl trivial
  have w459353 : w192414 sc.n (w835683 h η β r k₀ i) := by
    rw [hm]; exact fun l => w883580.w467794.w540474 (w898292 l) w823203
  have hL : w823203⁻¹ • w497057 S sc.n (w835683 h η β r k₀ i) Z (some 0) = w497057 S sc.n (s + b) Z (some 0) := by
    rw [← w802653 S w459353 w823203⁻¹ w512847, hm, smul_smul, inv_mul_cancel₀ w089129, one_smul]
  rw [hT, hT, hL]
  have hd := w920300.w047857.w925054.w849652 S w512847 w898292 w941848 (some 0)
  have w054873 := w825364 (P : ℕ) hh hη hR.w419725 (by linarith)
  have w638520 : Real.log 2 + η + Real.log Θ ≤ Θ := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Θ)
    have h2 := Real.log_two_lt_d9
    linarith
  have w908846 : ∀ l, w883580.Cone.w521941 (P : ℕ) sc.n ((s + b) l) (s l) ≤ (r : ℝ) * ((10 * η) ^ 2 * Θ) := by
    intro l
    have h1 : w883580.Cone.w521941 (P : ℕ) sc.n ((s + b) l) (s l) ≤
        r * ((10 * η) ^ 2 * (w099946 (P : ℕ)).real (w851890 h η k₀)) :=
      w661937 (P : ℕ) (s l) hη hrn
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w054873.trans w638520) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hsum : dist (w497057 S sc.n (s + b) Z (some 0)) (w497057 S sc.n s Z (some 0)) ^ 2 ≤
      (10 * η) ^ 2 * (r * Θ * (w021946 β r + 1)) := by
    rw [hd]
    calc ∑ l, w883580.Cone.w521941 (P : ℕ) sc.n ((s + b) l) (s l) ≤ ∑ _l : Fin (w021946 β r + 1), (r : ℝ) * ((10 * η) ^ 2 * Θ) :=
          Finset.sum_le_sum fun l _ => w908846 l
      _ = (10 * η) ^ 2 * (r * Θ * (w021946 β r + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have habs := Real.abs_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at habs
  exact (le_abs_self _).trans habs

end w920300.v468098.w137839.w383917

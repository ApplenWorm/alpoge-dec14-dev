module

public import P.M72789
public import P.M19270
import P.M16271
import P.M89028

@[expose] public section

open Finset Filter Topology

namespace w357961

open v100803 w043413

set_option linter.unusedSectionVars false

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def v386819 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  w264436 (X := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => w472680 {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

private theorem w954792 (x : ℝ) : Nonempty (Fin ⌈Real.exp x⌉₊) :=
  ⟨⟨0, Nat.ceil_pos.2 (Real.exp_pos x)⟩⟩

private theorem w638217 (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (Nat.le_ceil _)

private theorem w609759 {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have h2 := Real.one_le_exp hx
  have h3 := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith

private theorem w189765 {x : ℝ} (hx : 0 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ x + 1 :=
  (Real.log_le_iff_le_exp ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (w609759 hx)

private theorem w920420 [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    v386819 E len ρ (fun _ => ⟨e, t⟩) = 1 :=
  (w492503 (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) _ e fun _ => t).trans (by simp [w472680])

theorem w727241 : Integral (v386819 E len ρ) := Integral.w264436 fun _ => w376850 _

theorem w502368 (hE : E.Nonempty) : v386819 E len ρ ≠ 0 := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := w954792 (ρ / len e)
  have : Nonempty Λ := ⟨e.1⟩
  exact Function.ne_iff.2 ⟨_, (w920420 ⟨e, he⟩ t).trans_ne one_ne_zero⟩

theorem w121280 (z) : |(v386819 E len ρ z : ℝ)| ≤ 1 := by
  by_cases hz : v386819 E len ρ z = 0
  · simp [hz]
  obtain ⟨e, x, rfl⟩ := w321852 hz
  have : Nonempty Λ := ⟨e.1.1⟩
  rw [v386819, w492503, w472680]
  split_ifs <;> simp

theorem w612881 (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hx : 0 ≤ ρ / l := div_nonneg hρ hl.le
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Fintype.card_eq_zero, card_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have w745764 : (0 : ℝ) < #E := Nat.cast_pos.2 hE.card_pos
  have hcard : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤ #E * Real.exp (ρ / l + 1) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (Real.exp (ρ / l + 1)) fun e _ => ?_).trans_eq (by simp)
    have hle := h e e.2
    refine (w609759 (div_nonneg hρ (hl.le.trans hle))).trans ?_
    gcongr
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := w954792 (ρ / len e)
  have : Nonempty (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) := ⟨⟨⟨e, he⟩, t⟩⟩
  refine (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard).trans_eq ?_
  rw [Real.log_mul w745764.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]

theorem v412880.w130503 (F : v412880 Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (w156992 (v386819 E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.v479103 _⟩
  obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.w147118 _ _) (hlen e he).le,
    fun e' w681963 => (div_le_iff₀ (hlen e' w681963)).1 (hmax e' w681963), fun ρ _ => le_trans ?_ (F.w072943 _ id ⟨e, he⟩)⟩
  rw [F.w273235, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left (w638217 _) (F.w147118 _ _)

theorem v412880.v212980 (F : v412880 Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (w156992 (v386819 E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  rw [← Fintype.card_coe E]
  refine F.w044907 _ id (add_nonneg hρ hL) fun e => ?_
  obtain ⟨h0, hL, hd⟩ := h e e.2
  rw [F.w273235, Fintype.card_fin]
  calc _ ≤ len e * (ρ / len e + 1) :=
        mul_le_mul hd (w189765 (div_nonneg hρ h0.le)) (Real.log_natCast_nonneg _) h0.le
    _ = ρ + len e := by field_simp
    _ ≤ ρ + L := by linarith

theorem w394033 {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ) (hE : E.Nonempty) (hρ : 0 < ρ)
    (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    w356815 (w372561 en A) (w857491 m (v386819 E len ρ)) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨t₀⟩ := w954792 (ρ / len e₀)
  have : Nonempty Λ := ⟨e₀.1⟩
  let N : E → ℝ := fun e => ∑ w ∈ w635608 en e, Real.log (Fintype.card (A w))
  have hN : ∀ e, 0 ≤ N e := fun e => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  let k : E → ℕ := fun e => ⌈len e * N e / ρ⌉₊
  have w195095 := w531307 A en E k (fun e => ⌈Real.exp (ρ / len e)⌉₊) (fun w => (h w).imp_right And.left)
    fun e => w772537 A _ (by
      have h1 : len e * N e / ρ ≤ k e := Nat.le_ceil _
      rw [div_le_iff₀ hρ] at h1
      rw [← mul_div_assoc, le_div_iff₀' (hlen e e.2)]
      exact h1)
  have hsum : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (w646052 en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    obtain ⟨-, w713276, hwe⟩ := mem_filter.1 hw
    exact hwe ▸ ((h w).resolve_left w713276).2
  have hk : (∑ e, k e : ℝ) ≤ m := by
    have h1 : (∑ e, k e : ℝ) ≤ ∑ e : E, (len e * N e / ρ + 1) := sum_le_sum fun e _ =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_coe, nsmul_one] at h1
    refine h1.trans (le_of_mul_le_mul_left ?_ hρ)
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
    linarith
  have w220495 : ∀ e : E, w356815 (w472680 {e.1.1, e.1.2}) (v386819 E len ρ) :=
    w356815.w189308 (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => w472680 {e.1.1, e.1.2}
  refine (w195095.trans (w356815.w127807 fun i => w220495 i.1)).trans (w473463 _ (w920420 ⟨e₀, he₀⟩ t₀) ?_)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact_mod_cast hk

theorem w159040 [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : v412880 Λ), F.val (w156992 (B i) id) ≤ a i * F.val (w156992 T₁ id) + c i * F.val (w156992 T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) ≤ α →
      ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ), (J : ℝ) ≤ Real.exp (η * j) ∧
        w127807 (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          w476846 (Real.exp (r * (j + α + β))) (R t) (w595371 (w857491 α T₁) (w857491 β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have w018422 : 0 < η / 2 := half_pos hη
  have h0 : ∀ i, w595371 (w857491 (a i) T₁) (w857491 (c i) T₂) ≠ 0 := fun i => w085598 (w825182 h₁.2 _) (w825182 h₂.2 _)
  have w462571 : ∀ i, ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, w352358 (K * Real.exp (η / 2 * n)) (H ^ n) (w857491 n (B i))
      (w857491 n (w595371 (w857491 (a i) T₁) (w857491 (c i) T₂))) := fun i => by
    have w637352 := v949032.w720757 (S := B i) (h0 i) (fun F => by
      rw [F.mul _ _ _ (w825182 h₁.2 _) (w825182 h₂.2 _), F.pow, F.pow]
      exact h i F) w018422
    obtain ⟨m, hm, J, w513829, hres⟩ := ((eventually_gt_atTop 0).and w637352).exists
    exact w352358.v879051 (h0 i) w018422.le hm w513829 hres
  choose K H hK hH w462571 using w462571
  have w152520 : ∀ i, 0 ≤ H i := fun i => zero_le_one.trans (hH i)
  have w837062 : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => w152520 i
  have hl₁ := w271042 T₁
  have hl₂ := w271042 T₂
  refine ⟨∑ i, H i + v596482 T₁ + v596482 T₂, ?_⟩
  have w657095 : Tendsto (fun j : ℕ => Real.exp (η / 2 * j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop w018422)
  filter_upwards [w657095.eventually_ge_atTop (∏ i, K i)] with j hj ω α β hα hβ
  refine (w352358.w983708 h₁ h₂ (H := ∑ i, H i) (fun i n => (w462571 i n).mono le_rfl
    (pow_le_pow_left₀ (w152520 i) (single_le_sum (fun i _ => w152520 i) (mem_univ i)) n)) ω hα hβ).mono ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine (mul_le_mul_of_nonneg_right (w205747 w837062 j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hα0 : (0 : ℝ) ≤ α := α.cast_nonneg
    have w814361 : (0 : ℝ) ≤ β := β.cast_nonneg
    nlinarith [mul_nonneg w837062 hα0, mul_nonneg w837062 w814361, mul_nonneg hl₁ hj0, mul_nonneg hl₁ w814361, mul_nonneg hl₂ hj0,
      mul_nonneg hl₂ hα0]

end w357961

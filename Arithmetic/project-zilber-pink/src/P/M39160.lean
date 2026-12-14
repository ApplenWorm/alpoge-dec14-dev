import Mathlib
import P.M35656

set_option autoImplicit false

namespace w581521.w260135
open Filter Topology

theorem w992675 (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 0 < n) :
    ‖((n : ℚ_[l]))⁻¹‖ ≤ n := by
  have hn' : (n : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [norm_inv]
  rw [Padic.norm_eq_zpow_neg_valuation hn', Padic.valuation_natCast, zpow_neg, inv_inv,
    zpow_natCast]
  exact_mod_cast Nat.le_of_dvd hn pow_padicValNat_dvd

theorem w255074 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ∀ i j, ‖X i j‖ ≤ r) :
    ∀ n : ℕ, ∀ i j, ‖(X ^ (n + 1)) i j‖ ≤ r ^ (n + 1) := by
  intro n
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _) fun k _ => ?_
    rw [norm_mul, pow_succ]
    exact mul_le_mul (ih i k) (hX k j) (norm_nonneg _) (pow_nonneg hr _)

theorem w793844 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℚ_[l]) (hg : ∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) : ∃ A, w435135 g A := by
  refine ⟨_, hg, Summable.hasSum ?_⟩
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with w350856
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [w350856]; apply inv_lt_one_of_one_lt₀; nlinarith
  have w220495 : ∀ k : ℕ, ∀ i j, ‖(((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) i j‖ ≤
      ((k : ℝ) + 1) * r ^ (k + 1) := by
    intro k i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have hc : ‖((-1) ^ k / (k + 1) : ℚ_[l])‖ ≤ (k : ℝ) + 1 := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := w992675 l (k + 1) (Nat.succ_pos k)
      push_cast at this
      exact this
    exact mul_le_mul hc (w255074 _ hr0 hg k i j) (norm_nonneg _) (by positivity)
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * r ^ (k + 1)) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun k => ?_
    simp [Function.comp]
  refine Pi.summable.mpr fun i => Pi.summable.mpr fun j => ?_
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun k => w220495 k i j) hlim

theorem w243135 (l : ℕ) [Fact l.Prime] (k : ℕ) :
    ∀ i : ℕ, i < l ^ k → ‖((-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l])) - 1‖ ≤ (i : ℝ) * ((l : ℝ) ^ k)⁻¹ := by
  have w239942 : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  have hN : ‖((l : ℚ_[l]) ^ k)‖ = ((l : ℝ) ^ k)⁻¹ := by
    rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < l ^ k := by omega
    have hb := ih hi'
    set b : ℚ_[l] := (-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) with w860044
    set ε : ℚ_[l] := ((l : ℚ_[l]) ^ k) * ((i + 1 : ℕ) : ℚ_[l])⁻¹ with w262948
    have hi1 : ((i + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hrec : ((-1) ^ (i + 1) * ((l ^ k - 1).choose (i + 1) : ℚ_[l])) = b * (1 - ε) := by
      have hc := Nat.choose_succ_right_eq (l ^ k - 1) i
      have hsub : ((l ^ k - 1 - i : ℕ) : ℚ_[l]) = (l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l]) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
        push_cast; ring
      have hc' : ((l ^ k - 1).choose (i + 1) : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l]) =
          ((l ^ k - 1).choose i : ℚ_[l]) * ((l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l])) := by
        rw [← hsub]; exact_mod_cast hc
      have w120835 : ((l ^ k - 1).choose (i + 1) : ℚ_[l]) =
          ((l ^ k - 1).choose i : ℚ_[l]) * ((l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l])) *
            ((i + 1 : ℕ) : ℚ_[l])⁻¹ := by
        rw [← hc', mul_assoc, mul_inv_cancel₀ hi1, mul_one]
      rw [w120835, w860044, w262948]
      field_simp
      ring
    have w638862 : ‖ε‖ ≤ ((i : ℝ) + 1) * ((l : ℝ) ^ k)⁻¹ := by
      rw [w262948, norm_mul, hN, mul_comm]
      have := w992675 l (i + 1) (Nat.succ_pos i)
      exact mul_le_mul_of_nonneg_right (this.trans_eq (by push_cast; ring)) (by positivity)
    have w316566 : ‖ε‖ ≤ 1 := by
      refine w638862.trans ?_
      have hlk : ((i : ℝ) + 1) ≤ (l : ℝ) ^ k := by exact_mod_cast hi.le
      have hpos : (0 : ℝ) < (l : ℝ) ^ k := by positivity
      rw [← div_eq_mul_inv, div_le_one hpos]; exact hlk
    have w310858 : ‖1 - ε‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      simp [w316566]
    rw [hrec]
    have hsplit : b * (1 - ε) - 1 = (b - 1) * (1 - ε) + (-ε) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖b - 1‖ * ‖1 - ε‖ ≤ ‖b - 1‖ * 1 := mul_le_mul_of_nonneg_left w310858 (norm_nonneg _)
        _ ≤ (i : ℝ) * ((l : ℝ) ^ k)⁻¹ := by rw [mul_one]; exact hb
        _ ≤ ((i + 1 : ℕ) : ℝ) * ((l : ℝ) ^ k)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); push_cast; linarith
    · rw [norm_neg]; push_cast; exact w638862

theorem w583361 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℚ_[l]) (N : ℕ) (hN : 0 < N) :
    ((N : ℚ_[l]))⁻¹ • ((X + 1) ^ N - 1) =
      ∑ i ∈ Finset.range N, (((N - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) • X ^ (i + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [(Commute.one_right X).add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right, Nat.add_sub_cancel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul]
  congr 1
  have h := Nat.add_one_mul_choose_eq n i
  have hn1 : ((n + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hi1 : ((i + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have h' : ((n + 1 : ℕ) : ℚ_[l]) * (n.choose i : ℚ_[l]) =
      ((n + 1).choose (i + 1) : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l]) := by exact_mod_cast h
  field_simp
  linear_combination h'.symm

theorem w367214 (i : ℕ) : ((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) ≤ 1 := by
  have h2i : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
    have := Nat.lt_two_pow_self (n := i + 1)
    exact_mod_cast this.le
  calc ((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) ≤ (2 ^ (i + 1)) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) := by
        gcongr
    _ = 1 := by rw [sq, ← mul_pow, ← mul_pow]; norm_num

theorem w469250 (i : ℕ) : ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  have h2i : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
    have := Nat.lt_two_pow_self (n := i + 1)
    exact_mod_cast this.le
  calc ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) ≤ 2 ^ (i + 1) * (1 / 4 : ℝ) ^ (i + 1) := by gcongr
    _ = (1 / 2 : ℝ) ^ (i + 1) := by rw [← mul_pow]; norm_num

theorem w041313 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : w435135 g A) :
    Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (nhds A) := by
  obtain ⟨hg, hA⟩ := h
  set X := g - 1 with hX
  have w711106 : g = X + 1 := by rw [hX, sub_add_cancel]
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have w239942 : 1 < l := (Fact.out : l.Prime).one_lt
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with w350856
  have hr0 : 0 ≤ r := by positivity
  have w807921 : r ≤ 1 / 4 := by
    rw [w350856, one_div]; apply inv_anti₀ (by norm_num); nlinarith
  set c : ℕ → ℚ_[l] := fun i => (-1) ^ i / (i + 1) with hc
  set t : ℕ → ℕ → Matrix ι ι ℚ_[l] := fun k i =>
    (((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) • X ^ (i + 1) with ht
  have hT : ∀ k, ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1) = ∑ i ∈ Finset.range (l ^ k), t k i := by
    intro k
    rw [w711106]
    have := w583361 X (l ^ k) (pow_pos (Fact.out : l.Prime).pos k)
    rw [Nat.cast_pow] at this
    exact this
  have w939748 : ∀ k, HasSum (t k) (∑ i ∈ Finset.range (l ^ k), t k i) := by
    intro k
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    have hpos : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
    have h0 : (l ^ k - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [ht, h0]
  have hdiff : ∀ k, HasSum (fun i => (c i • X ^ (i + 1)) - t k i)
      (A - ∑ i ∈ Finset.range (l ^ k), t k i) := fun k => hA.sub (w939748 k)
  have hbound : ∀ k i a b, ‖((c i • X ^ (i + 1)) - t k i) a b‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro k i a b
    have w982313 : ‖(X ^ (i + 1)) a b‖ ≤ (1 / 4 : ℝ) ^ (i + 1) :=
      (w255074 X hr0 hg i a b).trans (pow_le_pow_left₀ hr0 w807921 _)
    have hinv : ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ ≤ (i : ℝ) + 1 :=
      (w992675 l (i + 1) (Nat.succ_pos i)).trans_eq (by push_cast; ring)
    have hsq : ((-1 : ℚ_[l]) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    have w639332 : ‖c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹‖ =
        ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ * ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ := by
      rw [← norm_mul]
      have h1 : c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹ =
          -(-1) ^ i * (((-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1) *
            ((i + 1 : ℕ) : ℚ_[l])⁻¹) := by
        simp only [hc]
        push_cast
        rw [div_eq_mul_inv]
        linear_combination (((l ^ k - 1).choose i : ℚ_[l]) * ((i : ℚ_[l]) + 1)⁻¹) * hsq
      rw [h1, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have he : ((c i • X ^ (i + 1)) - t k i) a b =
        (c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) * (X ^ (i + 1)) a b := by
      simp only [ht, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [he, norm_mul, w639332]
    by_cases hik : i < l ^ k
    · have hb := w243135 l k i hik
      have hlk : ((l : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hl k)
      have hb' : ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ :=
        hb.trans (mul_le_mul (by linarith) hlk (by positivity) (by positivity))
      calc ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ * ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ *
            ‖(X ^ (i + 1)) a b‖
          ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ * ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) :=
            mul_le_mul (mul_le_mul hb' hinv (norm_nonneg _) (by positivity)) w982313 (norm_nonneg _)
              (by positivity)
        _ = (((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1)) * ((2 : ℝ) ^ k)⁻¹ := by ring
        _ ≤ 1 * ((2 : ℝ) ^ k)⁻¹ := by gcongr; exact w367214 i
        _ = ((2 : ℝ) ^ k)⁻¹ := one_mul _
    · have hki : k ≤ i + 1 := by
        have := Nat.lt_pow_self (n := k) w239942
        omega
      have hpos : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
      have h0 : (l ^ k - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero, mul_zero, zero_sub, norm_neg, norm_one, one_mul]
      calc ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ * ‖(X ^ (i + 1)) a b‖
          ≤ ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) :=
            mul_le_mul hinv w982313 (norm_nonneg _) (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ (i + 1) := w469250 i
        _ = ((2 : ℝ) ^ (i + 1))⁻¹ := by rw [one_div, inv_pow]
        _ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hki)
  have w023342 : ∀ k a b, ‖(A - ∑ i ∈ Finset.range (l ^ k), t k i) a b‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro k a b
    have hs : HasSum (fun i => ((c i • X ^ (i + 1)) - t k i) a b)
        ((A - ∑ i ∈ Finset.range (l ^ k), t k i) a b) :=
      Pi.hasSum.mp (Pi.hasSum.mp (hdiff k) a) b
    refine le_of_tendsto' ((continuous_norm.tendsto _).comp hs.tendsto_sum_nat) fun n => ?_
    simp only [Function.comp]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun i _ => hbound k i a b
  rw [show (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) =
      fun k => ∑ i ∈ Finset.range (l ^ k), t k i from funext hT]
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  have := w023342 k a b
  rw [Matrix.sub_apply, norm_sub_rev] at this
  exact this

theorem w744067 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℚ_[l]) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hP : ∀ i j, ‖P i j‖ ≤ s)
    (hQ : ∀ i j, ‖Q i j‖ ≤ t) : ∀ i j, ‖(P * Q) i j‖ ≤ s * t := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hs ht) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (hP i k) (hQ k j) (norm_nonneg _) hs

theorem w704250 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℚ_[l]) (hg : ∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    ∀ m : ℕ, ∀ i k, ‖(g ^ m - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with w350856
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [w350856]; apply inv_le_one_of_one_le₀; nlinarith
  intro m
  induction m with
  | zero => intro i k; simp [hr0]
  | succ m ih =>
    intro i k
    have he : g ^ (m + 1) - 1 = (g ^ m - 1) + (g ^ m - 1) * (g - 1) + (g - 1) := by
      rw [pow_succ]; noncomm_ring
    rw [he, Matrix.add_apply, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih i k) ?_)) (hg i k))
    exact (w744067 _ _ hr0 hr0 ih hg i k).trans (by nlinarith)

theorem w516237 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : w435135 g A) (m : ℕ) : w435135 (g ^ m) (m • A) := by
  obtain ⟨B, hB⟩ := w793844 (g ^ m) (w704250 g h.1 m)
  have h1 := w041313 _ _ hB
  set L : ℕ → ℚ_[l] := fun k => (l : ℚ_[l]) ^ k with hL
  set Y : ℕ → Matrix ι ι ℚ_[l] := fun k => (L k)⁻¹ • (g ^ l ^ k - 1) with hY
  have w359842 : Tendsto Y atTop (nhds A) := w041313 g A h
  have w262360 : ∀ k, L k ≠ 0 := fun k =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  have w469849 : ∀ k, g ^ l ^ k = 1 + L k • Y k := by
    intro k; simp only [hY]; rw [smul_smul, mul_inv_cancel₀ (w262360 k), one_smul, add_sub_cancel]
  have w759487 : ∀ k, (L k)⁻¹ • ((g ^ m) ^ l ^ k - 1) =
      ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) • Y k ^ (i + 1) := by
    intro k
    rw [show (g ^ m) ^ l ^ k = (g ^ l ^ k) ^ m by rw [← pow_mul, ← pow_mul, mul_comm], w469849 k,
      add_comm, (Commute.one_right (L k • Y k)).add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_pow, smul_smul, smul_smul]
    congr 1
    field_simp [w262360 k]
    ring
  have w788170 : Tendsto L atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun k => ‖L k‖) = fun k => ((l : ℝ) ^ k)⁻¹ := by
      funext k; simp only [hL]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
    rw [this]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : l.Prime).one_lt))
  have h2 : Tendsto (fun k => ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) •
      Y k ^ (i + 1)) atTop (nhds (∑ i ∈ Finset.range m, if i = 0 then (m : ℚ_[l]) • A else 0)) := by
    apply tendsto_finsetSum
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [if_true, pow_zero, mul_one, zero_add, pow_one, Nat.choose_one_right]
      exact w359842.const_smul _
    · rw [if_neg hi.ne']
      have hs : Tendsto (fun k => (m.choose (i + 1) : ℚ_[l]) * L k ^ i) atTop (nhds 0) := by
        have := (w788170.pow i).const_mul (m.choose (i + 1) : ℚ_[l])
        rwa [zero_pow hi.ne', mul_zero] at this
      have := hs.smul (w359842.pow (i + 1))
      rwa [zero_smul] at this
  have w959942 : (∑ i ∈ Finset.range m, if i = 0 then (m : ℚ_[l]) • A else 0) = m • A := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_ite_eq' (Finset.range m) 0, if_pos (Finset.mem_range.mpr hm),
        Nat.cast_smul_eq_nsmul]
  rw [w959942] at h2
  have w860464 : Tendsto (fun k => ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) •
      Y k ^ (i + 1)) atTop (nhds B) := by
    refine h1.congr fun k => ?_
    exact w759487 k
  have hBA : B = m • A := tendsto_nhds_unique w860464 h2
  exact ⟨w704250 g h.1 m, hBA ▸ hB.2⟩

theorem w807904 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : w435135 g A) : A ∈ Algebra.adjoin ℚ_[l] {g} := by
  set S := Algebra.adjoin ℚ_[l] ({g} : Set (Matrix ι ι ℚ_[l])) with hS
  have w005232 : IsClosed (Subalgebra.toSubmodule S : Set (Matrix ι ι ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  have w220495 : ∀ k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1) ∈ S := fun k =>
    S.smul_mem (S.pow_mem (S.sub_mem (Algebra.self_mem_adjoin_singleton _ _) S.one_mem) _) _
  exact w005232.mem_of_tendsto h.2.tendsto_sum_nat
    (Eventually.of_forall fun n => S.sum_mem fun k _ => w220495 k)

def w824264 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
  (g A : Matrix ι ι ℚ_[l]), w435135 g A → g ∈ Algebra.adjoin ℚ_[l] {A}

def w005709 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
  (j : ℚ_[l] →+* ℂ) (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, v164908 (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, w435135 g A ∧ B = A.map j}, v164908 A ≤ m

theorem w041705 (hadj : w824264) (w713276 : w005709) : w938007 := by
  intro l _ ι _ _ j
  refine ⟨fun g hg => w793844 g hg, fun g A h => ⟨?_, fun m => w516237 g A h m, w041313 g A h⟩,
    w713276 l ι j⟩
  exact le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hadj l ι g A h)))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (w807904 g A h)))

theorem w336989 (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 1 / 2 := by
  have w186242 : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  calc ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 2 ^ k * (1 / 4 : ℝ) ^ k := by gcongr
    _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = 1 / 2 := pow_one _

theorem w778270 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℚ_[l]) (w512847 : ∀ i j, ‖Z i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1))
      (∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1)) := by
  obtain ⟨B, -, hB⟩ := w793844 (1 + Z) (by simpa using w512847)
  simp only [add_sub_cancel_left] at hB
  exact hB.summable.hasSum

theorem w459869 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z W : Matrix ι ι ℚ_[l]) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (w512847 : ∀ i j, ‖Z i j‖ ≤ r)
    (hW : ∀ i j, ‖W i j‖ ≤ r) (hZW : ∀ i j, ‖(Z - W) i j‖ ≤ δ) :
    ∀ n : ℕ, ∀ i j, ‖(Z ^ (n + 1) - W ^ (n + 1)) i j‖ ≤ r ^ n * δ := by
  intro n
  induction n with
  | zero => simpa using hZW
  | succ n ih =>
    intro i j
    have he : Z ^ (n + 1 + 1) - W ^ (n + 1 + 1) =
        Z * (Z ^ (n + 1) - W ^ (n + 1)) + (Z - W) * W ^ (n + 1) := by
      rw [pow_succ' Z (n + 1), pow_succ' W (n + 1)]; noncomm_ring
    rw [he, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (w744067 _ _ hr (by positivity) w512847 ih i j).trans_eq ?_
      ring
    · refine (w744067 _ _ hδ (pow_nonneg hr _) hZW (w255074 W hr hW n) i j).trans_eq ?_
      ring

theorem w524971 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z W : Matrix ι ι ℚ_[l]) {δ : ℝ} (hδ : 0 ≤ δ) (w512847 : ∀ i j, ‖Z i j‖ ≤ ((l : ℝ) ^ 2)⁻¹)
    (hW : ∀ i j, ‖W i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) (hZW : ∀ i j, ‖(Z - W) i j‖ ≤ δ) :
    ∀ i j, ‖((∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1)) -
      (∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • W ^ (k + 1)) - (Z - W)) i j‖ ≤ δ / 2 := by
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with w350856
  have hr0 : 0 ≤ r := by positivity
  have w807921 : r ≤ 1 / 4 := by
    rw [w350856, one_div]; apply inv_anti₀ (by norm_num); nlinarith
  set c : ℕ → ℚ_[l] := fun k => (-1) ^ k / (k + 1) with hc
  have hs := ((w778270 Z w512847).sub (w778270 W hW)).sub
    (hasSum_ite_eq (0 : ℕ) (Z - W))
  intro a b
  have hs' := Pi.hasSum.mp (Pi.hasSum.mp hs a) b
  refine le_of_tendsto' ((continuous_norm.tendsto _).comp hs'.tendsto_sum_nat) fun n => ?_
  simp only [Function.comp]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; positivity
  · rw [if_neg hk.ne', sub_zero, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul]
    have w639332 : ‖c k‖ ≤ (k : ℝ) + 1 := by
      simp only [hc]
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := w992675 l (k + 1) (Nat.succ_pos k)
      exact (le_of_eq (by push_cast; ring)).trans (this.trans_eq (by push_cast; ring))
    have hd := w459869 Z W hr0 hδ w512847 hW hZW k a b
    calc ‖c k‖ * ‖(Z ^ (k + 1) - W ^ (k + 1)) a b‖ ≤ ((k : ℝ) + 1) * (r ^ k * δ) :=
          mul_le_mul w639332 hd (norm_nonneg _) (by positivity)
      _ ≤ ((k : ℝ) + 1) * ((1 / 4 : ℝ) ^ k * δ) := by gcongr
      _ = (((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k) * δ := by ring
      _ ≤ (1 / 2) * δ := by gcongr; exact w336989 k hk
      _ = δ / 2 := by ring

theorem w014531 : w824264 := by
  intro l _ ι _ _ g A h
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with w350856
  have hr0 : 0 ≤ r := by positivity
  set X := g - 1 with w836095
  have hX : ∀ i j, ‖X i j‖ ≤ r := h.1
  set T : Matrix ι ι ℚ_[l] → Matrix ι ι ℚ_[l] :=
    fun Z => ∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1) with hT
  have w018205 : T X = A := (w778270 X hX).unique h.2
  set S := Algebra.adjoin ℚ_[l] ({A} : Set (Matrix ι ι ℚ_[l])) with hS
  have w005232 : IsClosed (Subalgebra.toSubmodule S : Set (Matrix ι ι ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  have w001722 : A ∈ S := Algebra.self_mem_adjoin_singleton _ _
  have hTS : ∀ Z, (∀ i j, ‖Z i j‖ ≤ r) → Z ∈ S → T Z ∈ S := by
    intro Z w512847 hZS
    exact w005232.mem_of_tendsto (w778270 Z w512847).tendsto_sum_nat
      (Eventually.of_forall fun n => S.sum_mem fun k _ => S.smul_mem (S.pow_mem hZS _) _)
  set F : Matrix ι ι ℚ_[l] → Matrix ι ι ℚ_[l] := fun Z => A + Z - T Z with hF
  have w783819 : F X = X := by simp only [hF, w018205]; abel
  have key : ∀ n : ℕ, F^[n] 0 ∈ S ∧ ∀ i j, ‖(F^[n] 0 - X) i j‖ ≤ r * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨S.zero_mem, fun i j => ?_⟩
      simpa using hX i j
    | succ n ih =>
      obtain ⟨hmem, hb⟩ := ih
      set Z := F^[n] 0 with w508491
      have w512847 : ∀ i j, ‖Z i j‖ ≤ r := by
        intro i j
        have : Z i j = (Z - X) i j + X i j := by simp
        rw [this]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hb i j).trans ?_) (hX i j))
        calc r * (1 / 2) ^ n ≤ r * 1 := by
              gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
          _ = r := mul_one r
      rw [Function.iterate_succ_apply']
      refine ⟨S.sub_mem (S.add_mem w001722 hmem) (hTS Z w512847 hmem), fun i j => ?_⟩
      have hc := w524971 Z X (by positivity) w512847 hX hb i j
      have he : (F Z - X) = -((T Z - T X) - (Z - X)) := by
        simp only [hF]; rw [w018205]; abel
      rw [he, Matrix.neg_apply, norm_neg]
      refine hc.trans_eq ?_
      ring
  have htend : Tendsto (fun n => F^[n] 0) atTop (nhds X) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => r * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    have := (key n).2 a b
    rwa [Matrix.sub_apply] at this
  have w356625 : X ∈ S := w005232.mem_of_tendsto htend (Eventually.of_forall fun n => (key n).1)
  have : g = X + 1 := by rw [w836095, sub_add_cancel]
  rw [this]
  exact S.add_mem w356625 S.one_mem

theorem w398236 (w713276 : w005709) : w938007 := w041705 w014531 w713276

theorem w224668 {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l])) (hL : ∀ p ∈ L, w435135 p.1 p.2) :
    Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • ((L.map fun p => p.1 ^ l ^ k).prod - 1))
      atTop (nhds (L.map Prod.snd).sum) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp : w435135 p.1 p.2 := hL p (List.mem_cons_self)
    have ih' := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    set c : ℕ → ℚ_[l] := fun k => (l : ℚ_[l]) ^ k with hc
    have hc0 : ∀ k, c k ≠ 0 := fun k =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
    set Y : ℕ → Matrix ι ι ℚ_[l] := fun k => (c k)⁻¹ • (p.1 ^ l ^ k - 1) with hY
    set Q : ℕ → Matrix ι ι ℚ_[l] := fun k => (c k)⁻¹ • ((L.map fun p => p.1 ^ l ^ k).prod - 1)
      with hQ
    have w706453 : Tendsto Y atTop (nhds p.2) := w041313 p.1 p.2 hp
    have hct : Tendsto c atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun k => ‖c k‖) = fun k => ((l : ℝ) ^ k)⁻¹ := by
        funext k; simp only [hc]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
      rw [this]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
        (by exact_mod_cast (Fact.out : l.Prime).one_lt))
    have w759487 : ∀ k, (c k)⁻¹ • (((p :: L).map fun p => p.1 ^ l ^ k).prod - 1) =
        Y k + Q k + c k • (Y k * Q k) := by
      intro k
      have h1 : p.1 ^ l ^ k = 1 + c k • Y k := by
        simp only [hY]; rw [smul_smul, mul_inv_cancel₀ (hc0 k), one_smul, add_sub_cancel]
      have h2 : (L.map fun p => p.1 ^ l ^ k).prod = 1 + c k • Q k := by
        simp only [hQ]; rw [smul_smul, mul_inv_cancel₀ (hc0 k), one_smul, add_sub_cancel]
      rw [List.map_cons, List.prod_cons, h1, h2]
      have e : ∀ (a : ℚ_[l]) (U V : Matrix ι ι ℚ_[l]),
          (1 + a • U) * (1 + a • V) - 1 = a • (U + V + a • (U * V)) := by
        intro a U V
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, smul_add, smul_smul]
        abel
      rw [e (c k) (Y k) (Q k), smul_smul, inv_mul_cancel₀ (hc0 k), one_smul]
    have hlim : Tendsto (fun k => Y k + Q k + c k • (Y k * Q k)) atTop
        (nhds (p.2 + (L.map Prod.snd).sum + (0 : ℚ_[l]) • (p.2 * (L.map Prod.snd).sum))) :=
      (w706453.add ih').add (hct.smul (w706453.mul ih'))
    rw [zero_smul, add_zero] at hlim
    rw [List.map_cons, List.sum_cons]
    refine hlim.congr fun k => ?_
    rw [w759487 k]

end w581521.w260135

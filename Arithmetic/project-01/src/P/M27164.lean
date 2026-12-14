module
public import P.M20204

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w443164
open Matrix w439130.V.w564828
open Fintype (card)

def w694211 (n M : ℕ) (w : Option Nat.Primes) : ℚ :=
  w.elim (1 / (M : ℚ) ^ 2) fun q => if (q : ℕ) ≤ n then ((q : ℕ) : ℚ) ^ (Nat.log q (M ^ 2) + 2) else 1

theorem w194093 (n M : ℕ) (hM : 1 ≤ M) (w : Option Nat.Primes) : w694211 n M w ≠ 0 := by
  rcases w with _ | q
  · have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp [w694211, this]
  · have : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp only [w694211, Option.elim]
    split_ifs <;> simp [this]

private def w992275 (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 1)).subtype Nat.Prime

private theorem w954349 {n : ℕ} {q : Nat.Primes} : q ∈ w992275 n ↔ (q : ℕ) ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

private def w095766 (n : ℕ) : Finset (Option Nat.Primes) :=
  insert none ((w992275 n).map Function.Embedding.some)

private theorem w491992 {n M : ℕ} {w : Option Nat.Primes} (h : w694211 n M w ≠ 1) :
    w ∈ w095766 n := by
  rcases w with _ | q
  · simp [w095766]
  · have hq : (q : ℕ) ≤ n := by
      by_contra hq
      exact h (by simp [w694211, hq])
    simp [w095766, w954349, hq]

theorem w439180 (n M : ℕ) : (Function.support fun w => w694211 n M w - 1).Finite := by
  refine (w095766 n).finite_toSet.subset fun w hw => w491992 (M := M) ?_
  intro h
  exact hw (by simp [h])

private theorem w089404 (w : Option Nat.Primes) : w440787 w 1 = 1 := by
  rcases w with _ | q <;> simp [w440787]

private theorem w574520 (q : ℕ) [Fact q.Prime] (k : ℕ) : padicNorm q ((q : ℚ) ^ k) = ((q : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

private theorem w926960 (n : ℕ) : (w992275 n).card ≤ n + 1 :=
  calc (w992275 n).card = ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_subtype _ _
    _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

private theorem w279012 {n M : ℕ} (hM : 1 ≤ M) {q : Nat.Primes} (hq : (q : ℕ) ≤ n) :
    -(2 * Real.log M + 2 * Real.log (n + 1)) ≤ Real.log (w440787 (some q) (w694211 n M (some q))) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  set m := Nat.log q (M ^ 2)
  have w094685 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have w107972 : Real.log (w440787 (some q) (w694211 n M (some q))) = -((m + 2 : ℕ) * Real.log (q : ℕ)) := by
    simp only [w440787, w694211, Option.elim, hq, ↓reduceIte, w574520]
    push_cast
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have w462571 : ((q : ℕ) : ℝ) ^ m ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_log_le_self (q : ℕ) (pow_ne_zero 2 (by omega : M ≠ 0))
  have hm : (m : ℝ) * Real.log (q : ℕ) ≤ 2 * Real.log M := by
    have := Real.log_le_log (by positivity) w462571
    rwa [Real.log_pow, Real.log_pow] at this
  have hlq : Real.log (q : ℕ) ≤ Real.log (n + 1) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (show (q : ℕ) ≤ n + 1 by omega))
  rw [w107972]
  push_cast
  linarith

theorem w439368 (n M : ℕ) (hM : 1 ≤ M) :
    -((n + 2) * (2 * Real.log M + 2 * Real.log (n + 1))) ≤ ∑ᶠ w, Real.log (w440787 w (w694211 n M w)) := by
  set T := 2 * Real.log M + 2 * Real.log (n + 1)
  have w104236 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hln : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hsub : (Function.support fun w => Real.log (w440787 w (w694211 n M w))) ⊆ ↑(w095766 n) := by
    intro w hw
    refine w491992 (M := M) fun h => hw ?_
    simp [h, w089404]
  rw [finsum_eq_sum_of_support_subset _ hsub, w095766, Finset.sum_insert (by simp), Finset.sum_map]
  have hnone : Real.log (w440787 none (w694211 n M none)) = -(2 * Real.log M) := by
    simp only [w440787, w694211, Option.elim]
    push_cast
    rw [abs_of_nonneg (by positivity), one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hsum : ((w992275 n).card : ℝ) * (-T) ≤
      ∑ q ∈ w992275 n, Real.log (w440787 (Function.Embedding.some q) (w694211 n M (Function.Embedding.some q))) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun q hq => w279012 hM (w954349.1 hq)
  have hcard : ((w992275 n).card : ℝ) * T ≤ (n + 1) * T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w926960 n) (by positivity)
  rw [hnone]
  nlinarith

private theorem w307759 (w : Option Nat.Primes) (s t : ℚ) : w440787 w (s * t) = w440787 w s * w440787 w t := by
  rcases w with _ | q
  · simp [w440787, abs_mul]
  · simp [w440787, padicNorm.mul]

section Prime
variable (q : Nat.Primes) [Fact (q : ℕ).Prime]

private theorem w587585 : w440787 (some q) (q : ℕ) = (((q : ℕ) : ℝ))⁻¹ := by
  simp [w440787, padicNorm.padicNorm_p_of_prime]

omit [Fact (q : ℕ).Prime] in
private theorem w233017 {t : ℚ} (h : 0 ≤ padicValRat q t) : w440787 (some q) t ≤ 1 := by
  by_cases ht : t = 0
  · simp [w440787, ht]
  simp only [w440787, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht]
  have hq : (1 : ℚ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
  exact_mod_cast zpow_le_one_of_nonpos₀ hq (neg_nonpos.2 h)

private theorem w524008 {t : ℚ} (ht : t ≠ 0) : w440787 (some q) t = w440787 (some q) (q : ℕ) ^ padicValRat q t := by
  rw [w587585]
  simp only [w440787, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht, _root_.inv_zpow']
  push_cast
  rfl

private theorem w687131 {t : ℚ} (h : w440787 (some q) ((q : ℕ) * t) < 1) : 0 ≤ padicValRat q t := by
  by_cases ht : t = 0
  · simp [ht]
  have w190203 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  rw [w524008 q (mul_ne_zero w190203 ht), w587585, padicValRat.mul w190203 ht, padicValRat.self q.2.one_lt] at h
  have w094685 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [_root_.inv_zpow'] at h
  have := (zpow_lt_one_iff_right₀ w094685).1 h
  omega

omit [Fact (q : ℕ).Prime] in
private theorem w476858 {j : ℕ} (hj : j ≠ 0) : 1 ≤ w440787 (some q) j * (j : ℝ) := by
  have w190203 : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hle : ((q : ℕ) : ℚ) ^ padicValNat q j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd
  have key : (1 : ℚ) ≤ padicNorm q j * j := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hj), ← padicValRat_of_nat, _root_.zpow_neg, zpow_natCast,
      inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hle
  simp only [w440787, Option.elim]
  exact_mod_cast key

end Prime

theorem w457066 (hP : v131027.w110534) (hB : w638648) {𝒢 : Germ ℚ} {n M : ℕ} (hM : 1 ≤ M)
    {ι μ κ β : Type} [Fintype ι] [Fintype μ] [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (hξ : ∀ l, 𝒢.z.val (ξ l) ≠ 0)
    (hf : ∀ l, 𝒢.z.val (f l) ≠ 0) (h : 𝒢.v113175 n M ξ f v u) (w : Option Nat.Primes) (y : β → ℚ)
    (hy : w403795 w 1 (𝒢.z.val ∘ f) (y ᵥ* 𝒢.w581994 u f)) :
    ∃ y' : κ → ℚ, w403795 w 1 (𝒢.z.val ∘ ξ) (y' ᵥ* 𝒢.w581994 v ξ + (w694211 n M w • y) ᵥ* 𝒢.w581994 u ξ) := by
  classical
  have hcast : ∀ C : β → ℚ, (Rat.cast ∘ C : β → ℚ) = C := fun C => funext fun _ => Rat.cast_id _
  obtain ⟨-, hBf⟩ := hB μ (𝒢.z.val ∘ f) hf
  obtain ⟨-, w027814⟩ := hB ι (𝒢.z.val ∘ ξ) hξ
  have w646646 : (0 : ℝ) < M := by exact_mod_cast hM
  rcases w with _ | q
  ·
    have hw := h (v131027.v485645 none) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hj : ∀ j : ℕ, j ≠ 0 → 1 ≤ w440787 none j * (j : ℝ) ^ 1 := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      simp only [w440787, Option.elim, Rat.cast_natCast, pow_one]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    obtain ⟨C', hC'⟩ := hw.1 1 hj (fun l => hy l)
    · refine ⟨((M : ℚ) ^ 2)⁻¹ • C', (w027814 none 1 _).2 fun l => ?_⟩
      have hs : w694211 n M none = ((M : ℚ) ^ 2)⁻¹ := by simp [w694211]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, w307759]
      have w107972 : w440787 none ((M : ℚ) ^ 2)⁻¹ = ((M : ℝ) ^ 2)⁻¹ := by simp [w440787]
      rw [w107972, inv_mul_le_iff₀ (by positivity), mul_one]
      simpa using hC' l
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have w190203 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  by_cases w516914 : (q : ℕ) ≤ n
  ·
    set m := Nat.log q (M ^ 2)
    have hw := h (v131027.v485645 (some q)) (((q : ℕ) : ℚ) • y)
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have ha : ∀ l, w440787 (some q) (((((q : ℕ) : ℚ) • y) ᵥ* 𝒢.w581994 u f) l / 𝒢.z.val (f l)) ≤ 1 := by
      intro l
      have hl := ((hBf (some q) 1 _).1 hy l).2
      simp only [Option.elim] at hl
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, w307759, w587585, inv_mul_le_iff₀ w190203,
        mul_one]
      exact hl
    obtain ⟨C', hC'⟩ := hw.1 1 (fun j hj => by simpa using w476858 q hj) ha
    · refine ⟨(((q : ℕ) : ℚ) ^ (m + 1)) • C', (w027814 (some q) 1 _).2 fun l => ?_⟩
      have hs : w694211 n M (some q) • y = (((q : ℕ) : ℚ) ^ (m + 1)) • (((q : ℕ) : ℚ) • y) := by
        rw [smul_smul, ← pow_succ]
        simp [w694211, w516914, m]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, w307759]
      have w107972 : w440787 (some q) (((q : ℕ) : ℚ) ^ (m + 1)) = ((((q : ℕ) : ℝ)) ^ (m + 1))⁻¹ := by
        simp [w440787, w574520]
      have hlt : (M : ℝ) ^ 2 < ((q : ℕ) : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self q.2.one_lt (M ^ 2)
      rw [w107972, inv_mul_le_iff₀ (by positivity), mul_one]
      exact (hC' l).trans hlt.le
  ·
    have hqn' : n < (q : ℕ) := by omega
    have hs : w694211 n M (some q) = 1 := by simp [w694211, w516914]
    rw [hs, one_smul]
    obtain ⟨c, hc0, hc⟩ := hy
    have hw := h (v131027.v485645 (some q)) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hlt : w440787 (some q) (q : ℕ) < 1 := by
      rw [w587585]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
    obtain ⟨C', hC'⟩ := (hw.2 q q.2 hqn' (hP.2.1 q) hlt).2 c (w233017 q hc0)
      fun l => ⟨padicValRat q (𝒢.z.val (f l)), w524008 q (hf l), w233017 q (hc l)⟩
    exact ⟨C', c, hc0, fun l => w687131 q ((hC' l).2 _ (w524008 q (hξ l)))⟩

end w439130.V.w121505.w443164

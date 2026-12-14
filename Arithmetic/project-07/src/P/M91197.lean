import P.M51124

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial

theorem w785802 {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.log_sqrt hx
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
    linarith

theorem w930730 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (w513829 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (w768266 : (q : ℝ) ≤ 2 * (w885182 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ w455204 k * J ∧ Q' * Real.log q ≤ J ∧ (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) := ⟨_, rfl⟩
  have hJ' : m ^ 2 ≤ J := by rw [hm]; push_cast at w513829; norm_num at w513829 ⊢; linarith
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w181692 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ w578897
  have w167466 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ w578897 (by norm_num)
  have w233655 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ w578897 (by norm_num)
  have w614890 : (k : ℝ) ≤ (k : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ w578897 (show 1 ≤ 8 by norm_num)
  have w307765 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hm1 : 10 ^ 4 * (k : ℝ) ^ 8 ≤ m := by rw [hm]; nlinarith
  have w710219 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by rw [hm]; nlinarith
  have w062960 : (Q' : ℝ) * k ^ 2 ≤ m := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left w233655 w307765]
  have hm0 : 1 ≤ m := by linarith
  have w812727 : m ≤ J := by nlinarith
  have hS : m ≤ Real.sqrt J := by
    have h := Real.sqrt_le_sqrt hJ'
    rwa [Real.sqrt_sq (by linarith)] at h
  have w962639 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt J := by linarith
  have w890153 : (w885182 k : ℝ) = 4 * k := by unfold w885182; push_cast; ring
  have w547309 : 0 < (w885182 k : ℝ) * J := by rw [w890153]; exact mul_pos (by linarith) (by linarith)
  have hW : (w885182 k : ℝ) * J ≤ J * J := by
    rw [w890153]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w190203 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * Real.log ((w885182 k : ℝ) * J) := by
    calc Real.log q ≤ Real.log (2 * ((w885182 k : ℝ) * J) ^ 10) := Real.log_le_log w190203 w768266
      _ = Real.log 2 + 10 * Real.log ((w885182 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ w547309.ne'), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((w885182 k : ℝ) * J) ≤ 2 * Real.log J := by
    calc Real.log ((w885182 k : ℝ) * J) ≤ Real.log (J * J) := Real.log_le_log w547309 hW
      _ = 2 * Real.log J := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h3 : Real.log J ≤ 2 * Real.sqrt J := w785802 (by linarith)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * Real.sqrt J := by linarith
  have w911673 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ Real.sqrt J * (41 * Real.sqrt J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * (Real.sqrt J * Real.sqrt J) := by ring
      _ = 41 * J := by rw [w962639]
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 ≤ m := by nlinarith
    have w376869 := mul_le_mul_of_nonneg_right h7 hL.le
    unfold w455204
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · have w376869 := mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le
    nlinarith

theorem w524744 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (w513829 : 0 ≤ J)
    (hr : (0 : ℝ) < w582906 n k) :
    J / w582906 n k ≤ w529005 n k q J * Real.log q ∧ (w529005 n k q J : ℝ) * Real.log q ≤ J / w582906 n k + Real.log q := by
  have h0 : 0 ≤ J / ((w582906 n k : ℝ) * Real.log q) := div_nonneg w513829 (mul_pos hr hL).le
  have h1 := Nat.le_ceil (J / ((w582906 n k : ℝ) * Real.log q))
  have h2 := Nat.ceil_lt_add_one h0
  have he : J / ((w582906 n k : ℝ) * Real.log q) * Real.log q = J / w582906 n k := by
    field_simp
  unfold w529005
  constructor
  · calc J / w582906 n k = J / ((w582906 n k : ℝ) * Real.log q) * Real.log q := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hL.le
  · calc (⌈J / ((w582906 n k : ℝ) * Real.log q)⌉₊ : ℝ) * Real.log q
        ≤ (J / ((w582906 n k : ℝ) * Real.log q) + 1) * Real.log q := mul_le_mul_of_nonneg_right h2.le hL.le
      _ = J / w582906 n k + Real.log q := by rw [add_mul, he, one_mul]

theorem w728151 {k : ℕ} (hk : 1 ≤ k) (x J : ℝ) : x / w885182 k * (w885182 k * J) = x * J := by
  have : (0 : ℝ) < w885182 k := by unfold w885182; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem w444708 {k : ℕ} (hk : 1 ≤ k) (J : ℝ) : 1 / (4 * (w885182 k : ℝ)) * (w885182 k * J) = J / 4 := by
  have : (0 : ℝ) < w885182 k := by unfold w885182; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem w373278 {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (w513829 : 0 ≤ J) : J ≤ w885182 k * J :=
  le_mul_of_one_le_left w513829 (by unfold w885182; exact_mod_cast (show 1 ≤ 4 * k by omega))

theorem w233950 {U : ℤ} (h : 0 < U) : v023688 U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [v023688, abs_of_pos (by linarith), max_eq_right h1]

theorem w293206 {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ v023688 U := by
  have h1 : ((q : ℝ) ^ i) ≤ max 1 |(U : ℝ)| :=
    le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _))
  rw [v023688, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hq) _) h1

theorem w052033 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    v023688 y ≤ i * Real.log q := by
  have w094685 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : max 1 |(y : ℝ)| ≤ (q : ℝ) ^ i :=
    max_le w094685 (by exact_mod_cast h)
  rw [v023688, ← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1

theorem w770837 {q m : ℕ} (hq : 0 < q) {x : ℤ} (h : v023688 x ≤ m * Real.log q) :
    |(x : ℝ)| ≤ (q : ℝ) ^ m := by
  have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : max 1 |(x : ℝ)| = Real.exp (v023688 x) := by
    rw [v023688, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have h2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
    rw [← Real.log_pow, Real.exp_log (pow_pos w190203 _)]
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (v023688 x) := h1
    _ ≤ Real.exp ((m : ℝ) * Real.log q) := Real.exp_le_exp.2 h
    _ = (q : ℝ) ^ m := h2

theorem w188585 {c : ℤ} {w993658 : ℕ} {J : ℝ} (w894379 : 0 < w993658) (h : (w993658 : ℝ) * v023688 c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / w993658) := by
  have h1 : v023688 c ≤ J / w993658 := by
    rw [le_div_iff₀ (by exact_mod_cast w894379)]; linarith
  have h2 : max 1 |(c : ℝ)| = Real.exp (v023688 c) := by
    rw [v023688, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (v023688 c) := h2
    _ ≤ Real.exp (J / w993658) := Real.exp_le_exp.2 h1

theorem w970465 {ι : Type} [Fintype ι] (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := by
    intro a ha i
    refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans h)
    by_cases hi : a i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      ext i
      have h2 := congrArg Fin.val (congrFun hab i)
      have h3 := key a ha i
      have h4 := key b hb i
      simp only at h2
      omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

theorem w278279 {ι : Type} (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {w993658 : ℕ} {J : ℝ} (w894379 : 0 < w993658)
    (hc : ∀ a, (w993658 : ℝ) * v023688 (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / w993658) * B ^ w110935 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (w188585 w894379 (hc d)) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ w110935 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := fun a => Finsupp.weight w a) hd)

theorem w233281 {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h0 : U.toNat ≠ 0 := by omega
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q h0)
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

theorem w129063 {Q' k : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (w513829 : 0 ≤ J) (h : a ≤ b) :
    (Q' : ℝ) * (a - b) ≤ w885182 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (w513829.trans (w373278 hk w513829))

theorem w401363 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

theorem w582365 {n k q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (w513829 : 0 ≤ J)
    (hr : (0 : ℝ) < w582906 n k) (hη : Real.log q ≤ w455204 k * J) :
    (w529005 n k q J : ℝ) * Real.log q ≤ w029735 n k * (w885182 k * J) := by
  have h := (w524744 (n := n) (k := k) (q := q) hL w513829 hr).2
  rw [w029735, w728151 hk]
  have : (1 / (w582906 n k : ℝ) + w455204 k) * J = J / w582906 n k + w455204 k * J := by ring
  linarith

theorem w504395 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (w513829 : 0 ≤ J)
    (hr : (0 : ℝ) < w582906 n k) {x : ℤ} {t : ℝ} (h : v023688 x ≤ t * J) :
    v023688 x ≤ ((w529005 n k q J * ⌈(w582906 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h1 : (w582906 n k : ℝ) * t ≤ ⌈(w582906 n k : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 := (w524744 (n := n) (k := k) (q := q) hL w513829 hr).1
  have h3 : t * J = ((w582906 n k : ℝ) * t) * (J / w582906 n k) := by field_simp
  calc v023688 x ≤ t * J := h
    _ = ((w582906 n k : ℝ) * t) * (J / w582906 n k) := h3
    _ ≤ (⌈(w582906 n k : ℝ) * t⌉₊ : ℝ) * (J / w582906 n k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg w513829 hr.le)
    _ ≤ (⌈(w582906 n k : ℝ) * t⌉₊ : ℝ) * (w529005 n k q J * Real.log q) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((w529005 n k q J * ⌈(w582906 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by push_cast; ring

theorem w458477 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (w171588 : v023688 U ≤ J / 4) (w928854 : Q' * Real.log q ≤ J) (w513829 : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤ 1 / (4 * (w885182 k : ℝ)) * (w885182 k * J) ∧
    (Q' : ℝ) * (v023688 U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ w885182 k * J := by
  obtain ⟨h1, h2⟩ := w233281 hq hU
  have a1 := w293206 (by omega) h1
  have a2 := w052033 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [w444708 hk]; linarith, ?_⟩
  calc (Q' : ℝ) * (v023688 U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := w928854
    _ ≤ w885182 k * J := w373278 hk w513829

theorem w666133 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (w171588 : v023688 U ≤ J / 4) (hη : Real.log q ≤ w455204 k * J) (w513829 : 0 ≤ J) (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / 4 + w455204 k) / w885182 k * (w885182 k * J) ∧
    (Q' : ℝ) * (v023688 (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ w885182 k * J := by
  obtain ⟨h1, h2⟩ := w233281 hq hU
  have a1 := w293206 (by omega) h1
  have h3 : 0 ≤ ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U := Int.emod_nonneg _ hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, w129063 hk w513829
    (w052033 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [w728151 hk]
  push_cast
  have : (1 / 4 + w455204 k) * J = J / 4 + w455204 k * J := by ring
  linarith

theorem w523825 {q : ℕ} (hq : 0 < q) {U : ℤ} (hU : 0 < U) (a i : ℕ) (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤ (q : ℤ) ^ (a + 1) := by
  have w595136 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) := by positivity
  have h1 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U =
      U * ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U) := by rw [Int.emod_def]; ring
  rw [h1, Int.mul_ediv_cancel_left _ hU.ne']
  have h2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U := Int.ediv_nonneg w595136 hU.le
  have h3 := Int.ediv_mul_le ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) hU.ne'
  have h4 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
  have h5 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) ≤ (q : ℤ) ^ (a + 1) * U := by
    rw [h4]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_of_nonneg h2]
  exact le_of_mul_le_mul_right (h3.trans h5) hU

theorem w393649 {n k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (w513829 : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < w582906 n k) (hη : Real.log q ≤ w455204 k * J) :
    ((w529005 n k q J + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / (w582906 n k : ℝ) + 2 * w455204 k) / w885182 k * (w885182 k * J) ∧
    (Q' : ℝ) * (v023688 (((q : ℤ) ^ w529005 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ w529005 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((w529005 n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ w885182 k * J := by
  obtain ⟨h1, -⟩ := w233281 hq hU
  have h2 := (w524744 (n := n) (k := k) (q := q) hL w513829 hr).2
  refine ⟨?_, w129063 hk w513829
    (w052033 (by omega) (w523825 (by omega) hU _ _ h1))⟩
  rw [w728151 hk]
  push_cast
  have : (1 / (w582906 n k : ℝ) + 2 * w455204 k) * J = J / w582906 n k + 2 * (w455204 k * J) := by ring
  linarith

theorem w184282 {ι : Type} [Fintype ι] {n k Q' w993658 q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (w513829 : 0 ≤ J) (hr : (0 : ℝ) < w582906 n k)
    (hIQ : (w529005 n k q J : ℝ) * Real.log q ≤ w029735 n k * (w885182 k * J))
    (w305288 : (Q' : ℝ) * k ^ 2 ≤ J) (w038899 : Q' + 1 ≤ w993658) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, v023688 (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (w472424 : v665907 k w993658 J U) (hU : 0 < eval z U) :
    ((w529005 n k q J * w110935 (w927159 n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (w110935 (w927159 n k τ) U : ℝ) * w029735 n k * (w885182 k * J) ∧
    (Q' : ℝ) * (v023688 ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((w529005 n k q J * w110935 (w927159 n k τ) U : ℕ) : ℝ) * Real.log q) ≤ w885182 k * J := by
  refine ⟨w401363 hIQ, ?_⟩
  have w190203 : 0 < q := by omega
  have w255358 : (0 : ℝ) < q := by exact_mod_cast w190203
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w894379 : 0 < w993658 := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ w529005 n k q J := one_le_pow₀ (by exact_mod_cast w190203)
  have w552476 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ w529005 n k q J) ^ w927159 n k τ l := by
    intro l
    rw [← pow_mul]
    exact w770837 w190203 (w504395 hL w513829 hr (hz l))
  have h1 := w278279 U z (w927159 n k τ) hB w552476 w894379 w472424.2
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have := (w970465 U w472424.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
    exact_mod_cast this
  have w417225 : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / w993658) * ((q : ℝ) ^ w529005 n k q J) ^ w110935 (w927159 n k τ) U :=
    mul_pos (Real.exp_pos _) (pow_pos (pow_pos w255358 _) _)
  have h2 : ((eval z U : ℤ) : ℝ) ≤
      ((k : ℝ) + 1) ^ k * (Real.exp (J / w993658) * ((q : ℝ) ^ w529005 n k q J) ^ w110935 (w927159 n k τ) U) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤ k * Real.log ((k : ℝ) + 1) +
      (J / w993658 + ((w529005 n k q J * w110935 (w927159 n k τ) U : ℕ) : ℝ) * Real.log q) := by
    calc Real.log ((eval z U : ℤ) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ k *
          (Real.exp (J / w993658) * ((q : ℝ) ^ w529005 n k q J) ^ w110935 (w927159 n k τ) U)) := Real.log_le_log w417225 h2
      _ = k * Real.log ((k : ℝ) + 1) +
          (J / w993658 + ((w529005 n k q J * w110935 (w927159 n k τ) U : ℕ) : ℝ) * Real.log q) := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (pow_pos (pow_pos w255358 _) _).ne', Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  obtain ⟨h4, -⟩ := w233281 hq hU
  have h5 := w293206 w190203 h4
  rw [w233950 hU] at h5
  have w911673 : v023688 ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤ (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    w052033 w190203 (abs_of_nonneg (by positivity)).le
  have h7 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have w382981 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have w376869 : (Q' : ℝ) * (J / w993658) ≤ J := by
    have w635949 : (0 : ℝ) < w993658 := by exact_mod_cast w894379
    have : (Q' : ℝ) ≤ w993658 := by exact_mod_cast (show Q' ≤ w993658 by omega)
    calc (Q' : ℝ) * (J / w993658) ≤ w993658 * (J / w993658) := mul_le_mul_of_nonneg_right this (div_nonneg w513829 w635949.le)
      _ = J := by field_simp
  have w004267 : v023688 ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
      ((w529005 n k q J * w110935 (w927159 n k τ) U : ℕ) : ℝ) * Real.log q ≤ k ^ 2 + J / w993658 := by
    rw [sq]; linarith
  calc (Q' : ℝ) * (v023688 ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((w529005 n k q J * w110935 (w927159 n k τ) U : ℕ) : ℝ) * Real.log q) ≤ Q' * (k ^ 2 + J / w993658) :=
        mul_le_mul_of_nonneg_left w004267 (Nat.cast_nonneg _)
    _ = Q' * k ^ 2 + Q' * (J / w993658) := by ring
    _ ≤ J + J := add_le_add w305288 w376869
    _ ≤ w885182 k * J := by unfold w885182; push_cast; nlinarith

theorem w814983 : w347913 := by
  intro ι κ φ _ _ _ n s k hι _ _ hn hnk _ w993658 Q' J z ρ u g τ γ q w513829 hQ hC hq w768266 l
  have hk : 1 ≤ k := by omega
  have w094685 := hq.one_lt
  obtain ⟨hL, hη, w928854, w305288, w632629⟩ := w930730 hk w513829 w094685 w768266
  have hr : (0 : ℝ) < w582906 n k := by
    unfold w582906; exact_mod_cast Nat.mul_pos (by positivity : 0 < 4 * (n + 1)) (pow_pos (by omega : 0 < k) 2)
  have hIQ := w582365 (n := n) hk hL w632629.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨w401363 (a := w529005 n k q J) (b := w927159 n k τ l) hIQ,
      w129063 hk w632629.le (w504395 hL w632629.le hr (hz l).1)⟩
  · refine ⟨hIQ, w129063 hk w632629.le ?_⟩
    show v023688 1 ≤ (w529005 n k q J : ℝ) * Real.log q
    have : v023688 1 = 0 := by simp [v023688]
    rw [this]; positivity
  · obtain ⟨hU, -⟩ := hu j j.2
    obtain ⟨w472424, -, hpos, w171588⟩ := hU f
    fin_cases a
    · exact w458477 (U := eval z (u j f)) hk w094685 hpos w171588 w928854 w632629.le
    · exact w184282 (U := u j f) hk w094685 hι hL w632629.le hr hIQ w305288 hQ (fun l => (hz l).1) w472424 hpos
    · exact w666133 (U := eval z (u j f)) hk w094685 hpos w171588 hη w632629.le (w529005 n k q J)
    · exact w393649 (U := eval z (u j f)) hk w094685 hpos w632629.le hL hr hη

end w439130.E.w735106

import P.M44798

noncomputable section
namespace w403962.w089526
open w357961 MvPolynomial

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private lemma w546515 {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private lemma w015877 (hk : 1 ≤ k) : (0 : ℝ) < w330807 k := by
  unfold w330807; exact_mod_cast (show 0 < 4 * k by omega)

private lemma w791775 (hk : 1 ≤ k) : (0 : ℝ) < w283026 n k := by
  unfold w283026; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)

private lemma w147669 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (w513829 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (w768266 : (q : ℝ) ≤ 2 * (w330807 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ w776732 k * J ∧ Q' * Real.log q ≤ J ∧
      (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  set m : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with hm
  have hJ' : m ^ 2 ≤ J := by push_cast at w513829; linarith
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w181692 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ w578897
  have w167466 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ w578897 (by norm_num)
  have w233655 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ w578897 (by norm_num)
  have w307765 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have w710219 : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by nlinarith
  have w062960 : (Q' : ℝ) * k ^ 2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left w233655 w307765]
  have hm1 : 1 ≤ m := by nlinarith
  have w812727 : m ≤ J := by nlinarith
  have hS : m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have w962639 : √J * √J = J := Real.mul_self_sqrt (by linarith)
  have w890153 : (w330807 k : ℝ) = 4 * k := by unfold w330807; push_cast; ring
  have w547309 : 0 < (w330807 k : ℝ) * J := mul_pos (w015877 hk) (by linarith)
  have hW : (w330807 k : ℝ) * J ≤ J * J := by
    rw [w890153]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have w190203 : (0 : ℝ) < q := by positivity
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * (2 * Real.log J) := by
    calc Real.log q ≤ Real.log (2 * ((w330807 k : ℝ) * J) ^ 10) := Real.log_le_log w190203 w768266
      _ = Real.log 2 + 10 * Real.log ((w330807 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ w547309.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2 + 10 * Real.log (J * J) := by gcongr
      _ = Real.log 2 + 10 * (2 * Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := w546515 (x := J) (by linarith)
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have w911673 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ √J * (41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * J := by linear_combination 41 * w962639
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 * Real.log q ≤ m * Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [w776732, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le]

private lemma w976424 {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (w513829 : 0 ≤ J)
    (hr : (0 : ℝ) < w283026 n k) :
    J / w283026 n k ≤ w005506 n k q J * Real.log q ∧
      (w005506 n k q J : ℝ) * Real.log q ≤ J / w283026 n k + Real.log q := by
  have h0 : 0 ≤ J / ((w283026 n k : ℝ) * Real.log q) := by positivity
  have he : J / ((w283026 n k : ℝ) * Real.log q) * Real.log q = J / w283026 n k := by
    field_simp
  unfold w005506
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J / ((w283026 n k : ℝ) * Real.log q) + 1) * Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J / w283026 n k + Real.log q := by rw [add_mul, he, one_mul]

private lemma w553513 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (w439130.v023688 x) := by
  rw [w439130.v023688, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

private lemma w233950 {U : ℤ} (h : 0 < U) : w439130.v023688 U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [w439130.v023688, abs_of_pos (by linarith), max_eq_right h1]

private lemma w293206 {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ w439130.v023688 U := by
  rw [w439130.v023688, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))

private lemma w052033 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    w439130.v023688 y ≤ i * Real.log q := by
  rw [w439130.v023688, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))

private lemma w233281 {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

private lemma w894566 (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := fun a ha i =>
    (Finsupp.le_degree i a).trans ((MvPolynomial.le_totalDegree ha).trans h)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    ext i
    have h2 := congrArg Fin.val (congrFun hab i)
    have := key a ha i
    have := key b hb i
    simp only at h2
    omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

omit [Fintype ι] in
private lemma w376017 (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {w993658 : ℕ} {J : ℝ} (w894379 : 0 < w993658)
    (hc : ∀ a, (w993658 : ℝ) * w439130.v023688 (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / w993658) * B ^ w940087 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd : w439130.v023688 (U.coeff d) ≤ J / w993658 := by
    rw [le_div_iff₀ (by exact_mod_cast w894379)]; linarith [hc d]
  refine mul_le_mul ((w553513 _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ w940087 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)

private lemma w717406 {q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (w513829 : 0 ≤ J)
    (hr : (0 : ℝ) < w283026 n k) {x : ℤ} {t : ℝ} (h : w439130.v023688 x ≤ t * J) :
    w439130.v023688 x ≤ ((w005506 n k q J * ⌈(w283026 n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h2 := (w976424 (n := n) (k := k) (q := q) hL w513829 hr).1
  calc w439130.v023688 x ≤ t * J := h
    _ = ((w283026 n k : ℝ) * t) * (J / w283026 n k) := by field_simp
    _ ≤ (⌈(w283026 n k : ℝ) * t⌉₊ : ℝ) * (w005506 n k q J * Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring

private lemma w756752 (hk : 1 ≤ k) (x J : ℝ) :
    x / w330807 k * (w330807 k * J) = x * J ∧
      1 / (4 * (w330807 k : ℝ)) * (w330807 k * J) = J / 4 := by
  have := w015877 hk
  constructor <;> field_simp

private lemma w370712 (hk : 1 ≤ k) {J : ℝ} (w513829 : 0 ≤ J) : J ≤ w330807 k * J :=
  le_mul_of_one_le_left w513829 (by unfold w330807; exact_mod_cast (show 1 ≤ 4 * k by omega))

private lemma w555593 {Q' : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (w513829 : 0 ≤ J)
    (h : a ≤ b) : (Q' : ℝ) * (a - b) ≤ w330807 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (w513829.trans (w370712 hk w513829))

private lemma w401363 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

private lemma w103641 {q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q)
    (w513829 : 0 ≤ J) (hr : (0 : ℝ) < w283026 n k) (hη : Real.log q ≤ w776732 k * J) :
    (w005506 n k q J : ℝ) * Real.log q ≤ w534108 n k * (w330807 k * J) := by
  have h := (w976424 (n := n) (k := k) (q := q) hL w513829 hr).2
  rw [w534108, (w756752 hk _ _).1]
  linarith [show (1 / (w283026 n k : ℝ) + w776732 k) * J =
    J / w283026 n k + w776732 k * J by ring]

private lemma w153346 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (w171588 : w439130.v023688 U ≤ J / 4) (w928854 : Q' * Real.log q ≤ J) (w513829 : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤
        1 / (4 * (w330807 k : ℝ)) * (w330807 k * J) ∧
      (Q' : ℝ) * (w439130.v023688 U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ w330807 k * J := by
  obtain ⟨h1, h2⟩ := w233281 hq hU
  have a1 := w293206 (by omega) h1
  have a2 := w052033 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(w756752 hk 0 J).2]; linarith, ?_⟩
  calc (Q' : ℝ) * (w439130.v023688 U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := w928854
    _ ≤ w330807 k * J := w370712 hk w513829

private lemma w593717 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (w171588 : w439130.v023688 U ≤ J / 4) (hη : Real.log q ≤ w776732 k * J) (w513829 : 0 ≤ J)
    (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / 4 + w776732 k) / w330807 k * (w330807 k * J) ∧
      (Q' : ℝ) * (w439130.v023688 (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ w330807 k * J := by
  obtain ⟨h1, h2⟩ := w233281 hq hU
  have a1 := w293206 (by omega) h1
  have h3 := Int.emod_nonneg ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, w555593 hk w513829
    (w052033 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(w756752 hk _ _).1]
  push_cast
  linarith [show (1 / 4 + w776732 k) * J = J / 4 + w776732 k * J by ring]

private lemma w748929 {q : ℕ} {U : ℤ} (hU : 0 < U) (a i : ℕ)
    (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤
      (q : ℤ) ^ (a + 1) := by
  set N := (q : ℤ) ^ a * (q : ℤ) ^ (i + 1)
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hU.ne',
    abs_of_nonneg (Int.ediv_nonneg (by positivity) hU.le)]
  have h5 : N ≤ (q : ℤ) ^ (a + 1) * U := by
    calc N = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right ((Int.ediv_mul_le N hU.ne').trans h5) hU

private lemma w638409 {Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ}
    (hU : 0 < U) (w513829 : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < w283026 n k)
    (hη : Real.log q ≤ w776732 k * J) :
    ((w005506 n k q J + 1 : ℕ) : ℝ) * Real.log q ≤
        (1 / (w283026 n k : ℝ) + 2 * w776732 k) / w330807 k * (w330807 k * J) ∧
      (Q' : ℝ) * (w439130.v023688 (((q : ℤ) ^ w005506 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ w005506 n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((w005506 n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ w330807 k * J := by
  obtain ⟨h1, -⟩ := w233281 hq hU
  have h2 := (w976424 (n := n) (k := k) (q := q) hL w513829 hr).2
  refine ⟨?_, w555593 hk w513829
    (w052033 (by omega) (w748929 hU _ _ h1))⟩
  rw [(w756752 hk _ _).1]
  push_cast
  linarith [show (1 / (w283026 n k : ℝ) + 2 * w776732 k) * J =
    J / w283026 n k + 2 * (w776732 k * J) by ring]

private lemma w876184 {Q' w993658 q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (w513829 : 0 ≤ J)
    (hr : (0 : ℝ) < w283026 n k)
    (hI : (w005506 n k q J : ℝ) * Real.log q ≤ w534108 n k * (w330807 k * J))
    (w305288 : (Q' : ℝ) * k ^ 2 ≤ J) (w038899 : Q' + 1 ≤ w993658) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, w439130.v023688 (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (w472424 : w439130.v665907 k w993658 J U)
    (hU : 0 < eval z U) :
    ((w005506 n k q J * w940087 (w445442 n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (w940087 (w445442 n k τ) U : ℝ) * w534108 n k * (w330807 k * J) ∧
      (Q' : ℝ) * (w439130.v023688 ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((w005506 n k q J * w940087 (w445442 n k τ) U : ℕ) : ℝ) * Real.log q) ≤
        w330807 k * J := by
  refine ⟨w401363 hI, ?_⟩
  set I := w005506 n k q J
  set E := w940087 (w445442 n k τ) U
  have w190203 : 0 < q := by omega
  have w255358 : (0 : ℝ) < q := by exact_mod_cast w190203
  have w894379 : 0 < w993658 := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ I := one_le_pow₀ (by exact_mod_cast hq.le)
  have w552476 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ I) ^ w445442 n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos w255358 _), Real.log_pow]
    exact (w553513 _).trans (Real.exp_le_exp.2 (w717406 hL w513829 hr (hz l)))
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    exact_mod_cast (w894566 U w472424.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have w417225 : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / w993658) * ((q : ℝ) ^ I) ^ E := by positivity
  have h2 : ((eval z U : ℤ) : ℝ) ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / w993658) * ((q : ℝ) ^ I) ^ E) :=
    (le_abs_self _).trans ((w376017 U z _ hB w552476 w894379 w472424.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤
      k * Real.log ((k : ℝ) + 1) + (J / w993658 + ((I * E : ℕ) : ℝ) * Real.log q) := by
    calc _ ≤ Real.log (((k : ℝ) + 1) ^ k * (Real.exp (J / w993658) * ((q : ℝ) ^ I) ^ E)) :=
          Real.log_le_log w417225 h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := w293206 w190203 (w233281 hq hU).1
  rw [w233950 hU] at h5
  have w911673 : w439130.v023688 ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    w052033 w190203 (abs_of_nonneg (by positivity)).le
  have h7 : k * Real.log ((k : ℝ) + 1) ≤ k * k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  have w376869 : (Q' : ℝ) * (J / w993658) ≤ J := by
    have w635949 : (0 : ℝ) < w993658 := by exact_mod_cast w894379
    calc (Q' : ℝ) * (J / w993658) ≤ w993658 * (J / w993658) := by gcongr; exact_mod_cast (by omega : Q' ≤ w993658)
      _ = J := by field_simp
  have w004267 : w439130.v023688 ((q : ℤ) ^ Nat.log q (eval z U).toNat) - ((I * E : ℕ) : ℝ) * Real.log q ≤
      k ^ 2 + J / w993658 := by
    rw [sq]; linarith
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q' : ℝ) * (k ^ 2 + J / w993658) := mul_le_mul_of_nonneg_left w004267 (Nat.cast_nonneg _)
    _ ≤ J + J := by rw [mul_add]; exact add_le_add w305288 w376869
    _ ≤ w330807 k * J := by unfold w330807; push_cast; nlinarith

theorem w163788 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {w993658 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (w513829 : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ w993658) (hC : w439130.w949381.w776062 s k w993658 J z ρ u g τ γ) (hq : q.Prime)
    (w768266 : (q : ℝ) ≤ 2 * (w330807 k * J) ^ 10) (l : w443265 ι φ s) :
    w706992 n k q J τ z u l * Real.log q ≤ w468229 n k τ u l * (w330807 k * J) ∧
      Q' * (w439130.v023688 (w797591 n k q J z u l) - w706992 n k q J τ z u l * Real.log q) ≤
        w330807 k * J := by
  have hk : 1 ≤ k := by omega
  have w094685 := hq.one_lt
  obtain ⟨hL, hη, w928854, w305288, w632629⟩ := w147669 hk w513829 w094685 w768266
  have hr : (0 : ℝ) < w283026 n k := w791775 hk
  have hI := w103641 (n := n) hk hL w632629.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨w401363 hI,
      w555593 hk w632629.le (w717406 hL w632629.le hr (hz l).1)⟩
  · refine ⟨hI, w555593 hk w632629.le ?_⟩
    simp only [w797591, w439130.v023688, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨w472424, -, hpos, w171588⟩ := (hu j j.2).1 f
    fin_cases a
    · exact w153346 hk w094685 hpos w171588 w928854 w632629.le
    · exact w876184 hk w094685 hι hL w632629.le hr hI w305288 hQ (fun l => (hz l).1) w472424 hpos
    · exact w593717 hk w094685 hpos w171588 hη w632629.le _
    · exact w638409 hk w094685 hpos w632629.le hL hr hη

end w403962.w089526

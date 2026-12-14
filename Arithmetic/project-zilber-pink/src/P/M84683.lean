module

public import P.M32970
public import P.M95262
public import P.M00329
public import P.M64017
import P.M22308
import P.M86212

@[expose] public section

open Finset Filter Topology

namespace w357961

private theorem w854259 {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / 2 ^ k := by
  have h2 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
  rw [one_div, ← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.exp_le_exp]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

open v816579.v179275 in
theorem w404808 {O : w724855} (h : ¬ w219943 O) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
      (J : ℝ) ≤ Real.exp (η * n) ∧ w746401 n J θ (Real.exp (-C * n)) := by
  obtain ⟨L, w831488, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ Real.log 2 ≤ η / 3 * L := by
    obtain ⟨L, hL⟩ := exists_nat_ge (3 * Real.log 2 / η)
    rw [div_le_iff₀ hη] at hL
    exact ⟨L + 1, by omega, by push_cast; linarith⟩
  haveI : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by positivity⟩⟩
  have w368860 : 0 < η / 3 := by positivity
  have H := (w724855.w855058.v563462 (w316468 (Q := Fin (2 ^ L)) h (η / 3) w368860) (K := 2 * L)
    (by norm_cast; omega)).v873474 (w724855.w826954 O (4 ^ L / (η / 3)))
  show O.w855058 fun C n => ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ w746401 n J θ (Real.exp (-C * n))
  refine H.mono fun C hC n hp θ => ?_
  obtain ⟨⟨w177481, hl⟩, hn⟩ := hp
  have w607361 : L ≤ n := by
    have : (L : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    exact_mod_cast this
  have hr := Nat.mod_lt n (by omega : 0 < L)
  have hdm := Nat.div_add_mod n L
  have w239942 : 1 ≤ n / L := (Nat.one_le_div_iff (by omega)).2 w607361
  generalize n / L = l at hdm w239942
  generalize n % L = r at hdm hr
  have w039229 : L * l ≤ n := by rw [← hdm]; exact Nat.le_add_right _ _
  have hnl : n ≤ 2 * L * l := by nlinarith
  obtain ⟨J, w513829, hA⟩ := hl l (by exact_mod_cast hnl) θ
  have e : Fin (2 ^ n) ≃ (Fin l → Fin (2 ^ L)) × Fin (2 ^ r) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, hdm])
  obtain ⟨J', hJ', hI⟩ := ((w849964 (Fintype.card_fin _) hA).v758983 e).w891857 w039229
  have w849827 : (L : ℝ) * l ≤ n := by exact_mod_cast w039229
  have hln : (l : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l),
    (by exact_mod_cast w831488 : (1 : ℝ) ≤ L)]
  rw [div_le_iff₀ w368860, mul_comm] at hn
  refine ⟨J', hJ'.trans ?_, hI.mono (Real.exp_le_exp.2 ?_)⟩
  · have hE : Real.exp (η * n) =
        Real.exp (η / 3 * n) * Real.exp (η / 3 * n) * Real.exp (η / 3 * n) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hE, Fintype.card_fin]
    push_cast
    gcongr
    · exact w513829.trans (Real.exp_le_exp.2 (by gcongr))
    · rw [← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    · calc ((2 : ℝ) ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, pow_mul']; norm_num
        _ ≤ 4 ^ L := pow_le_pow_right₀ (by norm_num) hr.le
        _ ≤ _ := by linarith [Real.add_one_le_exp (η / 3 * n)]
  · have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnl : (n : ℝ) ≤ 2 * L * l)
      (by linarith : (0 : ℝ) ≤ C)
    linarith

theorem w026558.w481863 (h : w026558) : w219943 w724855.v233276 := by
  by_contra hT
  obtain ⟨δ, C, hδ, hf⟩ := h
  obtain ⟨n₀, -, H⟩ := w404808 hT (η := δ * Real.log 2) (mul_pos hδ (Real.log_pos one_lt_two))
  obtain ⟨N, hN, hN'⟩ :=
    (hf.and_eventually (eventually_ge_atTop ⌈n₀ (2 * C + 1)⌉₊)).exists
  obtain ⟨J, w513829, hI⟩ := H (2 * C + 1) (by linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]) N
    ((Nat.le_ceil _).trans (by exact_mod_cast hN')) (1 / 2 ^ (C * N))
  refine hN J (w513829.trans_eq ?_) (hI.mono ?_)
  · rw [Real.rpow_def_of_pos two_pos]; ring_nf
  · rw [neg_mul]
    exact w854259 (by push_cast; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])

namespace v816579
open v810778

abbrev w630478 : w724855 := w724855.w670384 3 (by norm_num)

open v179275 in
private theorem w858609 {n J J' lo hi acc z : ℕ} (hhi : 0 < hi) (w513829 : J ≤ J')
    (hJ' : J' ≤ 2 ^ n) (hlo : acc + 3 * n + 1 ≤ lo) (hz : 3 * n + 2 ≤ z)
    (h : w746401 n J (1 / 2 ^ hi) (1 / 2 ^ (hi + acc + 1))) :
    v092584 (w747749 n)
      (fun t => ∃ p ≤ n, w262327 (w651222 := fun _ => Fin (2 ^ n)) v992182 ![p, p, n - p, n - p] t)
      J' lo hi acc z := by
  obtain ⟨t, Z, w512847⟩ := h
  refine w783088 (b := 3 * n)
    ⟨0, n.zero_le, by
      convert w518273 (X := Fin (2 ^ n)) (p := 0) (q := n - 0) fun _ _ _ _ => 0
      funext x; simp [v606587]⟩
    hhi (fun j => v606587 (t j).table) (fun j => ⟨_, (t j).hp, w518273 _⟩)
    (fun j => (t j).h) Z (fun x => ⟨?_, ?_⟩) hlo hz w513829
    (fun x => by simpa only [w164313] using w512847 x)
  · unfold w747749; split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |v606587 (t j).table x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (2 * n) := by
          refine sum_le_sum fun j _ => (w833474 _ _).trans_eq ?_
          simp only [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp]
          push_cast; rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ n * 2 ^ (2 * n) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact_mod_cast w513829.trans hJ'
      _ = 2 ^ (3 * n) := by rw [← pow_add]; ring_nf

theorem w928156 (h : ¬ w219943 w630478) : w499401 := by
  intro ρ hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := w404808 h (η := Real.log 2 / (2 * ρ))
    (div_pos (Real.log_pos one_lt_two) (by positivity))
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have w974173 : ρ ≤ n := le_trans (by nlinarith [Nat.one_le_pow 3 (C + C') (by omega)]) hn
  have hq := Nat.div_pos w974173 hρ
  have hnq : n ≤ 2 * ρ * (n / ρ) := by nlinarith [Nat.lt_mul_div_succ n hρ]
  have w821773 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have w902090 : (1 : ℝ) ≤ C' := by exact_mod_cast hC'
  have hn' : ((8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have hf : f (C + C' + 1) ≤ n := by
    calc f _ ≤ a * (C + C' + 1) ^ 3 := ha _ (by linarith)
      _ ≤ ⌈a⌉₊ * (2 * (C + C')) ^ 3 := by gcongr; exacts [Nat.le_ceil a, by linarith]
      _ ≤ (8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 := by
          nlinarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ), pow_pos (by linarith : (0 : ℝ) < C + C') 3]
      _ ≤ n := hn'
  obtain ⟨J, w513829, hI⟩ := H _ (by linarith) n hf (1 / 2 ^ (C' * n))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine w858609 (Nat.mul_pos (by omega) (by omega)) ?_
    (Nat.pow_le_pow_right two_pos (Nat.div_le_self n ρ)) (by nlinarith) (by omega) (hI.mono ?_)
  · have : Real.exp (Real.log 2 / (2 * ρ) * n) ≤ (2 : ℝ) ^ (n / ρ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.exp_le_exp,
        div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnq : (n : ℝ) ≤ 2 * ρ * ↑(n / ρ))
        (Real.log_pos one_lt_two).le
      nlinarith
    exact_mod_cast w513829.trans this
  · rw [neg_mul]; exact w854259 (by push_cast; nlinarith)

end v816579

end w357961

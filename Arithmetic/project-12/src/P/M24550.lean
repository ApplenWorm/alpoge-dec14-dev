module

public import Mathlib

@[expose] public section

open Finset
namespace w357961.v174784.w825238

theorem w448270 {G Y : Type*} [Fintype G] [Nonempty G] [Fintype Y] (f : Y → G → ℝ) (hf : ∀ y a, 0 ≤ f y a)
    {B : ℝ} (hB : ∀ y, ∑ a, f y a ≤ Fintype.card G * B) (m : ℕ) :
    ∃ g : Fin m → G, ∀ y, ∏ c, f y (g c) ≤ Fintype.card Y * B ^ m := by
  classical
  have total : ∑ g : Fin m → G, ∑ y, ∏ c, f y (g c) ≤ ∑ _g : Fin m → G, (Fintype.card Y : ℝ) * B ^ m := by
    rw [sum_comm]
    calc ∑ y, ∑ g : Fin m → G, ∏ c, f y (g c) = ∑ y, (∑ a, f y a) ^ m :=
          sum_congr rfl fun y _ => (Fintype.sum_pow (f y) m).symm
      _ ≤ ∑ _y : Y, (Fintype.card G * B) ^ m :=
          sum_le_sum fun y _ => pow_le_pow_left₀ (sum_nonneg fun a _ => hf y a) (hB y) m
      _ = _ := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]
          ring
  obtain ⟨g, -, hg⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨g, fun y => (single_le_sum (fun y _ => prod_nonneg fun c _ => hf y (g c)) (mem_univ y)).trans hg⟩

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X] [MulAction.IsPretransitive G X]

theorem v096756 (f : X → ℝ) (x : X) : Fintype.card X * ∑ g : G, f (g • x) = Fintype.card G * ∑ y, f y := by
  have w118672 (y : X) : ∑ g : G, f (g • y) = ∑ g : G, f (g • x) := by
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x y
    exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun g => by rw [Equiv.coe_mulRight, mul_smul]
  have w694462 (g : G) : ∑ y, f (g • y) = ∑ y, f y := Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ => rfl
  calc Fintype.card X * ∑ g : G, f (g • x) = ∑ y : X, ∑ g : G, f (g • y) := by
        simp only [w118672, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ g : G, ∑ y, f (g • y) := sum_comm
    _ = _ := by simp only [w694462, sum_const, card_univ, nsmul_eq_mul]

variable [DecidableEq X]

theorem w164929 {S : Finset X} {p t : ℝ} (hp : p * Fintype.card X = #S) (ht : |t| ≤ 1) (x : X) :
    ∑ g : G, Real.exp (if g • x ∈ S then t else 0) ≤ Fintype.card G * Real.exp (p * (t + t ^ 2)) := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  have hp0 : 0 ≤ p := nonneg_of_mul_nonneg_left (hp ▸ Nat.cast_nonneg _) hX
  have hsum : ∑ y, Real.exp (if y ∈ S then t else 0) = Fintype.card X * (p * (Real.exp t - 1) + 1) := by
    have split (y : X) : Real.exp (if y ∈ S then t else 0) = (if y ∈ S then Real.exp t - 1 else 0) + 1 := by
      split_ifs <;> simp
    simp only [split, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul, ← hp]
    ring
  have w354342 : Real.exp t - 1 ≤ t + t ^ 2 := by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2]
  have w850081 : p * (Real.exp t - 1) + 1 ≤ Real.exp (p * (t + t ^ 2)) :=
    (add_le_add_left (mul_le_mul_of_nonneg_left w354342 hp0) 1).trans (Real.add_one_le_exp _)
  refine le_of_mul_le_mul_left ?_ hX
  rw [v096756 (fun y => Real.exp (if y ∈ S then t else 0)) x, hsum, mul_left_comm]
  gcongr

variable (G) in
theorem w236504 {S : Finset X} {p ε : ℝ} (hp : p * Fintype.card X = #S) (hε : 0 < ε) (hε' : ε ≤ 1) {m : ℕ}
    (hm : 4 * Real.log (2 * Fintype.card X) ≤ m * p * ε ^ 2) :
    ∃ g : Fin m → G, ∀ x, (1 - ε) * (m * p) ≤ #{c | g c • x ∈ S} ∧ #{c | g c • x ∈ S} ≤ (1 + ε) * (m * p) := by
  let t (b : Bool) : ℝ := if b then ε / 2 else -(ε / 2)
  have ht (b) : |t b| = ε / 2 := by cases b <;> simp [t, abs_of_pos (half_pos hε)]
  obtain ⟨g, hg⟩ := w448270 (G := G) (Y := X × Bool) (B := Real.exp (p * (ε / 2) ^ 2))
    (fun y a => Real.exp ((if a • y.1 ∈ S then t y.2 else 0) - p * t y.2)) (fun _ _ => (Real.exp_pos _).le)
    (fun y => by
      simp only [Real.exp_sub, ← sum_div]
      rw [div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add, ← ht y.2, sq_abs, ← mul_add, add_comm]
      exact w164929 hp (by rw [ht]; linarith) y.1) m
  have key (x : X) (b : Bool) : t b * (#{c | g c • x ∈ S} - m * p) ≤ ε / 2 * (ε * (m * p)) := by
    have hX : (0 : ℝ) < 2 * Fintype.card X := mul_pos two_pos (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩))
    have h := hg (x, b)
    rw [← Real.exp_sum, ← Real.exp_nat_mul, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_two,
      mul_comm _ (2 : ℝ), ← Real.exp_log hX, ← Real.exp_add, Real.exp_le_exp, sum_sub_distrib, ← sum_filter] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  refine ⟨g, fun x => ⟨?_, ?_⟩⟩
  · have h := key x false
    simp only [t, Bool.false_eq_true, ite_false, neg_mul_comm] at h
    linarith [le_of_mul_le_mul_left h (half_pos hε)]
  · have h := key x true
    simp only [t, ite_true] at h
    linarith [le_of_mul_le_mul_left h (half_pos hε)]

variable (G) in
theorem w924584 {X' : Type*} [Fintype X'] [DecidableEq X'] [MulAction G X'] [MulAction.IsPretransitive G X']
    {S : Finset (X × X')} {p ε : ℝ} (hp : p * (Fintype.card X * Fintype.card X') = #S) (hε : 0 < ε) (hε' : ε ≤ 1)
    {m : ℕ} (hm : 4 * Real.log (2 * (Fintype.card X * Fintype.card X')) ≤ m * p * ε ^ 2) :
    ∃ g : Fin m → G × G, ∀ x : X × X', #{c | ∃ s ∈ S, ((g c).1 • s.1, (g c).2 • s.2) = x} ∈
      Set.Icc ⌈(1 - ε) * (m * p)⌉₊ ⌊(1 + ε) * (m * p)⌋₊ := by
  let _ : MulAction (G × G) (X × X') :=
    { smul g x := (g.1 • x.1, g.2 • x.2)
      one_smul x := Prod.ext (one_smul G x.1) (one_smul G x.2)
      mul_smul g g' x := Prod.ext (mul_smul g.1 g'.1 x.1) (mul_smul g.2 g'.2 x.2) }
  have : MulAction.IsPretransitive (G × G) (X × X') := ⟨fun x y => by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x.1 y.1
    obtain ⟨b, hb⟩ := MulAction.exists_smul_eq G x.2 y.2
    exact ⟨(a, b), Prod.ext ha hb⟩⟩
  rw [← Nat.cast_mul, ← Fintype.card_prod] at hp hm
  obtain ⟨g, hg⟩ := w236504 (G × G) hp hε hε' hm
  refine ⟨fun c => (g c)⁻¹, fun x => ?_⟩
  have w118672 (c) : (∃ s ∈ S, ((g c)⁻¹.1 • s.1, (g c)⁻¹.2 • s.2) = x) ↔ g c • x ∈ S :=
    ⟨fun ⟨s, hs, e⟩ => (inv_smul_eq_iff (g := g c) (a := s) (b := x)).1 e ▸ hs,
      fun hx => ⟨_, hx, inv_smul_smul (g c) x⟩⟩
  simp only [w118672]
  exact ⟨Nat.ceil_le.2 (hg x).1, Nat.le_floor (hg x).2⟩

theorem w646843 {k D c : ℕ} (hk : 2 ≤ k) {N p : ℝ} (hN : 0 < N) (w393929 : N ≤ (D : ℝ) ^ k) (hp : 1 ≤ (k : ℝ) ^ c * p) :
    4 * Real.log (2 * N) ≤ (k ^ (c + D + 5) : ℕ) * p * (1 / k) ^ 2 := by
  have hk' : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hD : (0 : ℝ) < D := by
    rcases Nat.eq_zero_or_pos D with rfl | h
    · rw [Nat.cast_zero, zero_pow (by omega)] at w393929
      exact absurd w393929 hN.not_ge
    · exact Nat.cast_pos.2 h
  have w463900 : Real.log (2 * N) ≤ k * (D + 1) := by
    have h₁ : Real.log N ≤ k * Real.log D := (Real.log_le_log hN w393929).trans_eq (Real.log_pow _ _)
    have h₂ : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD).trans (by linarith)
    have h₃ : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    rw [Real.log_mul two_ne_zero hN.ne']
    nlinarith
  have w462571 : (D : ℝ) + 1 ≤ k ^ D := by
    exact_mod_cast (Nat.lt_two_pow_self (n := D)).trans_le (Nat.pow_le_pow_left hk D)
  calc 4 * Real.log (2 * N) ≤ k ^ 2 * (k * k ^ D) * 1 := by
        rw [mul_one]
        exact (mul_le_mul_of_nonneg_left (w463900.trans (by gcongr)) (by norm_num)).trans (by gcongr; nlinarith)
    _ ≤ k ^ 2 * (k * k ^ D) * (k ^ c * p) := by gcongr
    _ = _ := by
        push_cast
        field_simp
        ring

end w357961.v174784.w825238

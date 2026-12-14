module

public import Mathlib

@[expose] public section

open Finset
namespace w357961.v174784.w825238

theorem w448270 {G Y : Type*} [Fintype G] [Nonempty G] [Fintype Y] (f : Y → G → ℝ)
    (hf : ∀ y a, 0 ≤ f y a) {B : ℝ} (hB : ∀ y, ∑ a, f y a ≤ Fintype.card G * B) (m : ℕ) :
    ∃ g : Fin m → G, ∀ y, ∏ c, f y (g c) ≤ Fintype.card Y * B ^ m := by
  have hs : ∑ g : Fin m → G, ∑ y, ∏ c, f y (g c) ≤ ∑ _g : Fin m → G, Fintype.card Y * B ^ m := by
    rw [sum_comm]; simp_rw [← Fintype.prod_sum, prod_const, card_univ, Fintype.card_fin]
    refine (sum_le_sum fun y _ => pow_le_pow_left₀ (sum_nonneg fun a _ => hf y a) (hB y) m).trans ?_
    simp [mul_pow]; ring_nf; rfl
  obtain ⟨g, -, hg⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hs
  exact ⟨g, fun y => (Finset.single_le_sum (fun y _ => Finset.prod_nonneg fun c _ => hf y (g c))
    (Finset.mem_univ y)).trans hg⟩

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
  [MulAction.IsPretransitive G X]

theorem v096756 (f : X → ℝ) (x : X) :
    Fintype.card X * ∑ g : G, f (g • x) = Fintype.card G * ∑ y, f y := by
  have key : ∀ y : X, ∑ g : G, f (g • y) = ∑ g : G, f (g • x) := by
    intro y
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x y
    simpa [mul_smul] using Equiv.sum_comp (Equiv.mulRight h) (fun g => f (g • x))
  calc _ = ∑ y : X, ∑ g : G, f (g • y) := by simp [key]
    _ = ∑ g : G, ∑ y : X, f (g • y) := Finset.sum_comm
    _ = ∑ _g : G, ∑ y, f y := Finset.sum_congr rfl fun g _ => Equiv.sum_comp (MulAction.toPerm g) f
    _ = _ := by simp

variable [DecidableEq X]

theorem w164929 {S : Finset X} {p t : ℝ} (hp : p * Fintype.card X = #S) (ht : |t| ≤ 1) (x : X) :
    ∑ g : G, Real.exp (if g • x ∈ S then t else 0) ≤
      Fintype.card G * Real.exp (p * (t + t ^ 2)) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hp0 : 0 ≤ p := nonneg_of_mul_nonneg_left (hp ▸ Nat.cast_nonneg _) hX
  have hc : ∑ g : G, (if g • x ∈ S then (1 : ℝ) else 0) = Fintype.card G * p := by
    have h := v096756 (G := G) (fun y => if y ∈ S then (1 : ℝ) else 0) x
    have hS : ∑ y : X, (if y ∈ S then (1 : ℝ) else 0) = #S := by simp
    exact mul_left_cancel₀ hX.ne' (by rw [h, hS, ← hp]; ring)
  have he : Real.exp t - 1 ≤ t + t ^ 2 := by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2]
  calc _ = ∑ g : G, (1 + (Real.exp t - 1) * if g • x ∈ S then 1 else 0) :=
          Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
    _ = Fintype.card G * (1 + p * (Real.exp t - 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc]; simp; ring
    _ ≤ Fintype.card G * Real.exp (p * (t + t ^ 2)) := by
          have := mul_le_mul_of_nonneg_left he hp0
          nlinarith [Real.add_one_le_exp (p * (t + t ^ 2))]

variable (G) in
theorem w236504 {S : Finset X} {p ε : ℝ} (hp : p * Fintype.card X = #S) (hε : 0 < ε)
    (hε' : ε ≤ 1) {m : ℕ} (hm : 4 * Real.log (2 * Fintype.card X) ≤ m * p * ε ^ 2) :
    ∃ g : Fin m → G, ∀ x, (1 - ε) * (m * p) ≤ #{c | g c • x ∈ S} ∧
      #{c | g c • x ∈ S} ≤ (1 + ε) * (m * p) := by
  let T : Bool → ℝ := fun b => if b then ε / 2 else -(ε / 2)
  have w857782 : ∀ b, |T b| ≤ 1 := by
    intro b; cases b <;> simp [T, abs_of_pos (by linarith : (0 : ℝ) < ε / 2)] <;> linarith
  have w944431 : ∀ b, T b ^ 2 = (ε / 2) ^ 2 := by intro b; cases b <;> simp [T]
  let f : X × Bool → G → ℝ := fun y a => Real.exp ((if a • y.1 ∈ S then T y.2 else 0) - p * T y.2)
  have hB : ∀ y, ∑ a, f y a ≤ Fintype.card G * Real.exp (p * (ε / 2) ^ 2) := by
    intro y
    calc _ = (∑ a : G, Real.exp (if a • y.1 ∈ S then T y.2 else 0)) * Real.exp (-(p * T y.2)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by rw [← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ Fintype.card G * Real.exp (p * (T y.2 + T y.2 ^ 2)) * Real.exp (-(p * T y.2)) := by
            gcongr; exact w164929 hp (w857782 y.2) y.1
      _ = _ := by rw [mul_assoc, ← Real.exp_add, w944431]; ring_nf
  obtain ⟨g, hg⟩ := w448270 f (fun _ _ => (Real.exp_pos _).le) hB m
  refine ⟨g, fun x => ?_⟩
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have key : ∀ b, T b * (#{c | g c • x ∈ S} - m * p) ≤
      Real.log (2 * Fintype.card X) + m * (p * (ε / 2) ^ 2) := by
    intro b
    rw [← Real.exp_le_exp]
    convert hg (x, b) using 1
    · simp only [f]; rw [← Real.exp_sum]; congr 1; simp [sum_sub_distrib, sum_ite]; ring
    · rw [Real.exp_add, Real.exp_log (by positivity), ← Real.exp_nat_mul, Fintype.card_prod,
        Fintype.card_bool]; push_cast; ring
  have h1 := key true
  have h2 := key false
  simp [T] at h1 h2
  constructor <;> nlinarith

variable (G) in
theorem w924584 {X' : Type*} [Fintype X'] [DecidableEq X'] [MulAction G X']
    [MulAction.IsPretransitive G X'] {S : Finset (X × X')} {p ε : ℝ}
    (hp : p * (Fintype.card X * Fintype.card X') = #S) (hε : 0 < ε) (hε' : ε ≤ 1) {m : ℕ}
    (hm : 4 * Real.log (2 * (Fintype.card X * Fintype.card X')) ≤ m * p * ε ^ 2) :
    ∃ g : Fin m → G × G, ∀ x : X × X', #{c | ∃ s ∈ S, ((g c).1 • s.1, (g c).2 • s.2) = x} ∈
      Set.Icc ⌈(1 - ε) * (m * p)⌉₊ ⌊(1 + ε) * (m * p)⌋₊ := by
  let _ : MulAction (G × G) (X × X') :=
    { smul := fun g x => (g.1 • x.1, g.2 • x.2)
      one_smul := fun x => Prod.ext (one_smul G x.1) (one_smul G x.2)
      mul_smul := fun g h x => Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2) }
  have : MulAction.IsPretransitive (G × G) (X × X') := ⟨fun x y => by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x.1 y.1
    obtain ⟨b, hb⟩ := MulAction.exists_smul_eq G x.2 y.2
    exact ⟨(a, b), Prod.ext ha hb⟩⟩
  obtain ⟨g, hg⟩ := w236504 (G × G) (S := S) (by rw [Fintype.card_prod]; push_cast; exact hp)
    hε hε' (by rw [Fintype.card_prod]; push_cast; exact hm)
  refine ⟨fun c => (g c)⁻¹, fun x => ?_⟩
  have w181343 : #{c | ∃ s ∈ S, (((g c)⁻¹).1 • s.1, ((g c)⁻¹).2 • s.2) = x} = #{c | g c • x ∈ S} := by
    congr 1; refine Finset.filter_congr fun c _ => ⟨?_, fun h =>
      ⟨((g c).1 • x.1, (g c).2 • x.2), h, by simp⟩⟩
    rintro ⟨s, hs, rfl⟩
    show ((g c).1 • ((g c)⁻¹).1 • s.1, (g c).2 • ((g c)⁻¹).2 • s.2) ∈ S
    simpa using hs
  rw [w181343]
  exact ⟨Nat.ceil_le.2 (hg x).1, Nat.le_floor (hg x).2⟩

theorem w646843 {k D c : ℕ} (hk : 2 ≤ k) {N p : ℝ} (hN : 0 < N) (w393929 : N ≤ (D : ℝ) ^ k)
    (hp : 1 ≤ (k : ℝ) ^ c * p) :
    4 * Real.log (2 * N) ≤ (k ^ (c + D + 5) : ℕ) * p * (1 / k) ^ 2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : 0 < D := Nat.pos_of_ne_zero <| by
    rintro rfl; rw [Nat.cast_zero, zero_pow (by omega)] at w393929; linarith
  have w463900 : Real.log (2 * N) ≤ k * (D + 1) := by
    have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hD' : Real.log D ≤ D - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast hD)
    have hN' : Real.log N ≤ k * Real.log D := (Real.log_le_log hN w393929).trans_eq (Real.log_pow _ _)
    rw [Real.log_mul (by norm_num) hN.ne']
    nlinarith
  have w462571 : ((D : ℝ) + 1) ≤ (k : ℝ) ^ D := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hk D))
  push_cast
  calc 4 * Real.log (2 * N) ≤ 4 * (k * (D + 1)) := by linarith
    _ ≤ (k : ℝ) ^ 2 * (k * k ^ D) := by gcongr; nlinarith
    _ ≤ ((k : ℝ) ^ c * p) * ((k : ℝ) ^ 2 * (k * k ^ D)) := le_mul_of_one_le_left (by positivity) hp
    _ = _ := by field_simp; ring

end w357961.v174784.w825238

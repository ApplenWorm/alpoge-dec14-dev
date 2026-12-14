import P.M31198

noncomputable section

open NumberField Module w439130.V.w618655

namespace w439130.w705092.w541206.w911996
open Cone v476208

private def w361044 (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

private theorem w292950 (a : ℕ) : a ^ 2 ≤ ack 3 a := by
  have h := ack_add_one_sq_lt_ack_add_three 0 a
  rw [ack_zero] at h
  exact le_trans (Nat.pow_le_pow_left (by omega) 2) h

private theorem w280212 (b : ℕ) : (b + 2) ^ 2 ≤ ack 3 b := by
  have h := ack_add_one_sq_lt_ack_add_three 0 b
  rw [ack_zero] at h
  exact h

private theorem w545721 (a : ℕ) : 2 ^ a ≤ ack 3 a := by
  rw [ack_three]
  have h1 : 2 ^ (a + 3) = 2 ^ a * 8 := by rw [pow_add]; norm_num
  have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  omega

private theorem w028954 (b : ℕ) : 2 * b + 99 ≤ ack 3 (b + 4) := by
  rw [ack_three]
  have h1 : 2 ^ (b + 4 + 3) = 2 ^ b * 128 := by rw [show b + 4 + 3 = b + 7 by ring, pow_add]; norm_num
  have h2 : b < 2 ^ b := Nat.lt_two_pow_self
  omega

private theorem w131568 (a : ℕ) : a.factorial ≤ 2 ^ (a ^ 2) :=
  calc a.factorial ≤ a ^ a := Nat.factorial_le_pow a
    _ ≤ (2 ^ a) ^ a := Nat.pow_le_pow_left Nat.lt_two_pow_self.le a
    _ = 2 ^ (a ^ 2) := by rw [← pow_mul, pow_two]

private theorem w254852 {f : ℕ → ℕ} {m : ℕ} (hf : ∀ x, f x ≤ ack m x) (b : ℕ) :
    ∀ k, f^[k] b ≤ ack (m + 1) (b + k)
  | 0 => (lt_ack_right _ _).le
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]
    exact (hf _).trans (ack_mono_right m (w254852 hf b k))

private theorem w816569 (b : ℕ) : w361044 b ≤ ack 5 b :=
  calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((b + 2) ^ 2) := by rw [← pow_mul, pow_two]
    _ ≤ ack 3 ((b + 2) ^ 2) := w545721 _
    _ ≤ ack 3 (ack 3 b) := ack_mono_right 3 (w280212 b)
    _ ≤ ack 5 b := (ack_ack_lt_ack_max_add_two 3 3 b).le

private theorem w052016 (b : ℕ) : w126701 w361044 b ≤ ack 12 (b + 4) := by
  have w832365 : w361044^[99] b ≤ ack 8 (b + 4) :=
    calc w361044^[99] b ≤ ack 6 (b + 99) := w254852 w816569 b 99
      _ ≤ ack 6 (ack 3 (b + 4)) := ack_mono_right 6 ((by omega : b + 99 ≤ 2 * b + 99).trans
          (w028954 b))
      _ ≤ ack 8 (b + 4) := (ack_ack_lt_ack_max_add_two 6 3 _).le
  have hb : b + 4 < ack 8 (b + 4) := lt_ack_right _ _
  have hsum : b + w361044^[99] b ≤ ack 10 (b + 4) :=
    calc b + w361044^[99] b ≤ ack 2 (ack 8 (b + 4)) := by rw [ack_two]; omega
      _ ≤ ack 10 (b + 4) := (ack_ack_lt_ack_max_add_two 2 8 _).le
  calc w126701 w361044 b ≤ ack 6 (b + w361044^[99] b) := w254852 w816569 b _
    _ ≤ ack 6 (ack 10 (b + 4)) := ack_mono_right 6 hsum
    _ ≤ ack 12 (b + 4) := (ack_ack_lt_ack_max_add_two 6 10 _).le

private theorem w562399 : w767388 w361044 := by
  refine ⟨fun a b hab => ?_, fun _ => le_rfl⟩
  unfold w361044
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem w212111 : v383889 1 w361044 (w126701 w361044) :=
  ⟨w562399, fun b => by rw [Function.iterate_one]⟩

private theorem w586498 {σ : Type} {P : MvPolynomial σ ℤ} {s s' : ℕ} (h : v992012 s P) (hs : s ≤ s') :
    v992012 s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem w666759 {Q : System} {s s' : ℕ} (h : Q.v074912 s) (hs : s ≤ s') : Q.v074912 s' :=
  ⟨h.1.trans hs, fun i => ⟨w586498 (h.2 i).1 hs,
    fun S => ⟨w586498 ((h.2 i).2 S).1 hs, w586498 ((h.2 i).2 S).2 hs⟩⟩⟩

private theorem w365990 (w903181 : v746865.w920195) (F : Type) [Field F] [NumberField F]
    (S : Set (FinitePlace F)) : 0 ≤ w563039 S + Real.log |(discr F : ℝ)| := by
  have h1 : 0 ≤ w563039 S := (w903181.1 F S S).1
  have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h2]

private theorem w785545 (w903181 : v746865.w920195) {Q : System} {r r' : ℕ} {ε ε' B B' : ℝ}
    (h : Q.w834680 r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : Q.w834680 r' ε' B' := by
  intro F _ _ hF x S hx hS w926297
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := h F (hF.trans hr) x S hx hS w926297
  refine ⟨E, inferInstance, inferInstance, inferInstance, a, b, ha, hb, hfin, hsum.trans ?_⟩
  have hP := w365990 w903181 F S
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hP) hB)
    (Nat.cast_nonneg _)

private theorem w167260 {g r : ℕ} {ε B B' : ℝ} (h : w803467 g r ε B) (hB : B ≤ B') :
    w803467 g r ε B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h1, h2, h3, h4⟩ := h F hF A S hA hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h1, h2, h3,
    h4.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem w448790 {g s : ℕ} (hg : g ≤ s) :
    s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 11 s := by
  have hp : 4 * g + 4 ≤ ack 4 s :=
    calc 4 * g + 4 ≤ ack 2 (ack 2 s) := by rw [ack_two, ack_two]; omega
      _ ≤ ack 4 s := (ack_ack_lt_ack_max_add_two 2 2 s).le
  have hp2 : 2 ^ (4 * g + 4) ^ 2 ≤ ack 7 s :=
    calc 2 ^ (4 * g + 4) ^ 2 ≤ ack 3 ((4 * g + 4) ^ 2) := w545721 _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (w292950 _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 4 s) := ack_mono_right 5 hp
      _ ≤ ack 7 s := (ack_ack_lt_ack_max_add_two 5 4 s).le
  have hn : (4 * g + 2) ^ 4 ≤ ack 5 (4 * g + 4) :=
    calc (4 * g + 2) ^ 4 ≤ ((4 * g + 4) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_left (by omega) 4
      _ ≤ ack 3 ((4 * g + 4) ^ 2) := w292950 _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (w292950 _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
  have w740289 : small g ≤ ack 9 s :=
    calc small g = ((4 * g + 2) ^ 4).factorial := rfl
      _ ≤ 2 ^ (((4 * g + 2) ^ 4) ^ 2) := w131568 _
      _ ≤ ack 3 (((4 * g + 2) ^ 4) ^ 2) := w545721 _
      _ ≤ ack 3 (ack 3 ((4 * g + 2) ^ 4)) := ack_mono_right 3 (w292950 _)
      _ ≤ ack 5 ((4 * g + 2) ^ 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 5 (4 * g + 4)) := ack_mono_right 5 hn
      _ ≤ ack 7 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 5 5 _).le
      _ ≤ ack 7 (ack 4 s) := ack_mono_right 7 hp
      _ ≤ ack 9 s := (ack_ack_lt_ack_max_add_two 7 4 s).le
  have w742092 : ack 7 s ≤ ack 9 s := ack_le_ack (by norm_num) le_rfl
  have hs : s ≤ ack 9 s := (lt_ack_right 9 s).le
  calc s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 9 s * (3 * ack 9 s) := Nat.mul_le_mul hs (by omega)
    _ ≤ ack 2 (ack 9 s) ^ 2 := by rw [ack_two]; nlinarith
    _ ≤ ack 3 (ack 2 (ack 9 s)) := w292950 _
    _ ≤ ack 5 (ack 9 s) := (ack_ack_lt_ack_max_add_two 3 2 _).le
    _ ≤ ack 11 s := (ack_ack_lt_ack_max_add_two 5 9 s).le

private theorem w965592 {g s : ℕ} (hg : g ≤ s) : w126701 w361044 g + s + 6 ≤ ack 19 (s + 4) := by
  have h1 := (w052016 g).trans (ack_mono_right 12 (by omega : g + 4 ≤ s + 4))
  have h2 : s + 4 < ack 12 (s + 4) := lt_ack_right _ _
  calc w126701 w361044 g + s + 6 ≤ ack 2 (ack 12 (s + 4)) := by rw [ack_two]; omega
    _ ≤ ack 14 (s + 4) := (ack_ack_lt_ack_max_add_two 2 12 _).le
    _ ≤ ack 19 (s + 4) := ack_le_ack (by norm_num) le_rfl

private theorem w614039 {g s t : ℕ} (hg : g ≤ s) (hst : s ≤ t) (ht : t + 6 ≤ ack 19 (s + 4)) :
    ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 19 (s + 5) := by
  have hX := (w448790 hg).trans (ack_le_ack (by norm_num : 11 ≤ 18) (by omega : s ≤ t + 5))
  calc ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 2 (ack 18 (t + 5)) := by
        rw [ack_two]; omega
    _ ≤ ack 17 (ack 18 (t + 5)) := ack_le_ack (by norm_num) le_rfl
    _ = ack 18 (t + 6) := (ack_succ_succ 17 (t + 5)).symm
    _ ≤ ack 18 (ack 19 (s + 4)) := ack_mono_right 18 ht
    _ = ack 19 (s + 5) := (ack_succ_succ 18 (s + 4)).symm

private theorem w568702 (w903181 : v746865.w920195) (w960936 : v636811)
    (w727006 : w717738 System.v602443) (w382262 : w717738 System.w738162)
    (height : w992774 fun s => ack 18 (s + 5)) (w396544 : w746099) {g t r : ℕ} {ε : ℝ}
    (hg : 0 < g) (ht : w126701 w361044 g ≤ t) (hr : r ≤ t) (hε : 1 / ((t : ℝ) + 1) ≤ ε) :
    w803467 g r ε (ack 18 (t + 5) + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g)) := by
  refine w396544 g r ε _ hg fun S₀ hS => ?_
  obtain ⟨Q, co, cell, hD, hsize⟩ := w960936 _ _ w212111 g S₀ hg hS
  have hQ := height t Q (w666759 hsize ht) (w727006 g S₀ Q co cell hg hD) (w382262 g S₀ Q co cell hg hD)
  exact ⟨Q, co, cell, hD, w785545 w903181 hQ hr hε le_rfl⟩

theorem w330071 : w867137 := by
  intro w903181 w960936 w727006 w382262 height w396544
  refine ⟨fun s g hg hgs => ?_, fun g r hg ε hε => ?_⟩
  · have hε : 1 / (((w126701 w361044 g + s : ℕ) : ℝ) + 1) ≤ 1 / ((s : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ w126701 w361044 g)])
    refine w167260 (w568702 w903181 w960936 w727006 w382262 height w396544 hg
      (by omega) (by omega) hε) ?_
    exact_mod_cast w614039 hgs (by omega) (by have := w965592 hgs; omega)
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨_, w568702 w903181 w960936 w727006 w382262 height w396544 (t := w126701 w361044 g + r + n) hg
      (by omega) (by omega) ?_⟩
    generalize w126701 w361044 g = J
    have hn' : (n : ℝ) ≤ ((J + r + n : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : 1 < n * ε := (div_lt_iff₀ hε).mp hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end w439130.w705092.w541206.w911996

module
public import P.M46566

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

namespace w376775

private lemma w866580 (hR : w708169) (hT : w311898)
    (K : ℕ → ℕ) (hK : w320756 K) (N x y z : ℕ) (hN : K 0 + 7 ≤ N) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ N + y ^ N = z ^ N) : False := by
  obtain ⟨X, Y, Z, hX, hY, hXY, w552470⟩ := hR N x y z (by omega) hx hy h
  exact hT K hK N X Y Z hX hY hXY w552470 hN

end w376775

open w376775 in
theorem w418141 : w376775 := by
  intro w870891 w828013 w840424 hV4 w394784 w216720 K κ C hK hC N hN a b a' b' hab hab' heq
  unfold w236745 at hN
  have w595136 : N ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = 0 := by omega
    subst hb
    have h0 : b' ^ N = 0 := by
      rw [zero_pow w595136, add_zero] at heq
      omega
    have : b' = 0 := (pow_eq_zero_iff w595136).mp h0
    omega
  rcases Nat.eq_zero_or_pos b' with hb' | hb'
  · obtain rfl : a' = 0 := by omega
    subst hb'
    have h0 : b ^ N = 0 := by
      rw [zero_pow w595136, add_zero] at heq
      omega
    have : b = 0 := (pow_eq_zero_iff w595136).mp h0
    omega
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos a' with ha' | ha'
  · subst ha ha'
    rw [zero_pow w595136, zero_add, zero_add] at heq
    exact ⟨rfl, Nat.pow_left_injective w595136 heq⟩
  · subst ha
    rw [zero_pow w595136, zero_add] at heq
    exact (w866580 w870891 w828013 K hK N a' b' b (by omega) ha' hb' heq.symm).elim
  · subst ha'
    rw [zero_pow w595136, zero_add] at heq
    exact (w866580 w870891 w828013 K hK N a b b' (by omega) ha hb heq).elim
  · by_cases h1 : a = a'
    · subst h1
      exact ⟨rfl, Nat.pow_left_injective w595136 (Nat.add_left_cancel heq)⟩
    by_cases h2 : a = b'
    · subst h2
      have w917417 : b ^ N = a' ^ N := by omega
      have : b = a' := Nat.pow_left_injective w595136 w917417
      omega
    exfalso
    obtain ⟨g, A, B, A', B', hg, rfl, rfl, rfl, rfl, hcop, hE⟩ :=
      w840424 N a b a' b' (by omega) ha hb ha' hb' heq
    have hA : 0 < A := Nat.pos_of_mul_pos_left ha
    have hB : 0 < B := Nat.pos_of_mul_pos_left hb
    have hA' : 0 < A' := Nat.pos_of_mul_pos_left ha'
    have hB' : 0 < B' := Nat.pos_of_mul_pos_left hb'
    have w188998 : A ≠ A' := fun h => h1 (by rw [h])
    have hAB' : A ≠ B' := fun h => h2 (by rw [h])
    exact w216720 κ C hC N A B A' B' hA hB hA' hB' w188998 hE (w394784 N A B A' B' hcop)
      (hV4 N A B A' B' (by omega) hA hB hA' hB' w188998 hAB' hE) (by omega)

end w439130.w409989.w451509

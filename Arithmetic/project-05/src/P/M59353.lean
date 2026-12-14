module
public import P.M46566

@[expose] public section

namespace w439130.w409989.w451509

namespace w002355

theorem w427933 {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hac : a ≠ c) (w437290 : a ≠ d) (h : a + b = c + d) :
    w387988.w820413 ![a, b, -c, -d] := by
  intro s w713276 hs
  obtain ⟨x, hx⟩ := w713276
  obtain ⟨y, hy⟩ : ∃ y, y ∉ s := by
    by_contra! w264725
    exact hs (Finset.eq_univ_of_forall w264725)
  have hsum : ∑ i ∈ s, ![a, b, -c, -d] i
      = ∑ i, if i ∈ s then ![a, b, -c, -d] i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Fin.sum_univ_four]
  have w660186 : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s ∨ (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s := by
    fin_cases x <;> simp_all
  have hout : (0 : Fin 4) ∉ s ∨ (1 : Fin 4) ∉ s ∨ (2 : Fin 4) ∉ s ∨ (3 : Fin 4) ∉ s := by
    fin_cases y <;> simp_all
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
    by_cases h2 : (2 : Fin 4) ∈ s <;> by_cases h3 : (3 : Fin 4) ∈ s <;>
    simp [h0, h1, h2, h3] at w660186 hout ⊢ <;> omega

end w002355

open w002355 in
theorem w771540 : w002355 := by
  intro N A B A' B' hN hA hB hA' hB' w188998 hAB' heq
  have w595136 : N ≠ 0 := by omega
  have hinj : Function.Injective fun n : ℕ => n ^ N := Nat.pow_left_injective w595136
  refine w427933 (a := (A : ℤ) ^ N) (b := (B : ℤ) ^ N) (c := (A' : ℤ) ^ N)
    (d := (B' : ℤ) ^ N) (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
    (by exact_mod_cast heq)
  · intro h
    exact w188998 (hinj (by exact_mod_cast h))
  · intro h
    exact hAB' (hinj (by exact_mod_cast h))

end w439130.w409989.w451509

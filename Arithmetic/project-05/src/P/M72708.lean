module
public import P.M95185

@[expose] public section

namespace w387988.w514921

open Polynomial

private theorem w067169 {c m p : ℤ} (hc : Squarefree c)
    (hp : Prime p) (hpc : p ∣ c) (hsq : IsSquare (c * m)) : p ∣ m := by
  obtain ⟨y, hy⟩ := hsq
  obtain ⟨d, rfl⟩ := hpc
  obtain ⟨z, rfl⟩ : p ∣ y := (hp.dvd_or_dvd ⟨d * m, by rw [← hy]; ring⟩).elim id id
  have hdm : d * m = p * (z * z) := mul_left_cancel₀ hp.ne_zero (by linear_combination hy)
  have hpd : ¬ p ∣ d := fun ⟨e, he⟩ => hp.not_isUnit (hc p ⟨e, by rw [he]; ring⟩)
  exact (hp.dvd_or_dvd ⟨z * z, hdm⟩).resolve_left hpd

private theorem w304807 {g : ℤ[X]} {r p : ℕ} (hg : g.IsPrimitive)
    (w795580 : g.natDegree ≤ r) (hp : p.Prime) (hrp : r < p) :
    ∃ i ≤ r, ¬ (p : ℤ) ∣ g.eval (i : ℤ) := by
  have := Fact.mk hp
  by_contra! h
  have w190203 : g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    refine (Nat.prime_iff_prime_int.mp hp).not_isUnit (hg _ ((C_dvd_iff_dvd_coeff _ _).mpr ?_))
    intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg (coeff · n) h0
  let Z : Finset (ZMod p) := (Finset.range (r + 1)).image (fun i : ℕ => (i : ZMod p))
  have w512847 : Z.card = r + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := congrArg ZMod.val hij
    simp only [ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hsub : Z.val ⊆ (g.map (Int.castRingHom (ZMod p))).roots := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
    rw [mem_roots w190203, IsRoot, eval_natCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have h1 := card_le_degree_of_subset_roots hsub
  have h2 := natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := g)
  omega

theorem w922276 : w830204 := by
  intro r J c g hc hg w795580 w422802 hsq
  have hle : ∀ p ∈ c.natAbs.primeFactors, p ≤ r := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpc : (p : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    by_contra! hrp
    obtain ⟨i, hi, hni⟩ := w304807 hg w795580 hpp hrp
    exact hni (w067169 hc (Nat.prime_iff_prime_int.mp hpp) hpc
      (hsq i (by omega)))
  rw [← Int.natAbs_dvd, Int.natCast_dvd_natCast,
    ← Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hc)]
  exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => (Nat.prime_of_mem_primeFactors hp).dvd_factorial.mpr (hle p hp)

end w387988.w514921

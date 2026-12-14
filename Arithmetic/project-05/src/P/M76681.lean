module
public import P.M46178

@[expose] public section

namespace w387988.w533159

open NumberField IsDedekindDomain WithZero

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private theorem w627722 {x : ℤᵐ⁰} (hx : 1 < x) : 0 < log x :=
  lt_log_of_exp_lt (by simpa using hx)

private theorem w127430 {x : ℤᵐ⁰} (hx0 : x ≠ 0) (hx : x < 1) : log x < 0 :=
  (log_lt_iff_lt_exp hx0).2 (by simpa using hx)

private theorem w424115 {x : ℤᵐ⁰} (hx : x ≤ 1) : log x ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (log_le_iff_le_exp hx0).2 (by simpa using hx)

private theorem w351330 {M : ℕ} {p : Fin M → F} (hp : ∀ j, v.valuation F (p j) ≤ 1)
    (z : F) (i : Fin M) :
    (log (v.valuation F (z - p i))).toNat + (-log (v.valuation F (z - p i))).toNat ≤
        ∑ j, w831729 v (z - p j) + w725331 v z ∧
      (1 < v.valuation F z → 0 < log (v.valuation F (z - p i))) := by
  by_cases hz : 1 < v.valuation F z
  · have heq : v.valuation F (z - p i) = v.valuation F z :=
      Valuation.map_sub_eq_of_lt_left _ ((hp i).trans_lt hz)
    have hpos := w627722 hz
    refine ⟨?_, fun _ ↦ heq ▸ hpos⟩
    rw [heq, w725331]
    omega
  · have hle : v.valuation F (z - p i) ≤ 1 :=
      Valuation.map_sub_le _ (not_lt.1 hz) (hp i)
    have hneg := w424115 hle
    refine ⟨?_, fun h ↦ absurd h hz⟩
    have hsum : w831729 v (z - p i) ≤ ∑ j, w831729 v (z - p j) :=
      Finset.single_le_sum (f := fun j ↦ w831729 v (z - p j)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    rw [w831729] at hsum
    omega

private theorem w888074 {x y r : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = r ^ 2) :
    log (v.valuation F x) + log (v.valuation F y) = 2 * log (v.valuation F r) := by
  have hxy := congrArg (fun t ↦ log (v.valuation F t)) h
  simp only [map_mul, map_pow, log_pow, nsmul_eq_mul] at hxy
  rw [log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)] at hxy
  exact_mod_cast hxy

theorem w175347 : w129513 := by
  intro F _ _ M p q v z w hM hsep hz hw hsq w562577
  obtain ⟨hp, hq, -, -⟩ := hsep
  obtain ⟨i, hi⟩ : ∃ i, log (v.valuation F (z - p i)) ≠ 0 ∨ log (v.valuation F (w - q i)) ≠ 0 := by
    rcases w562577 with h | h | ⟨i, h⟩ | ⟨i, h⟩
    · exact ⟨⟨0, hM⟩, .inl ((w351330 v hp z _).2 h).ne'⟩
    · exact ⟨⟨0, hM⟩, .inr ((w351330 v hq w _).2 h).ne'⟩
    · exact ⟨i, .inl (w127430 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hz i))) h).ne⟩
    · exact ⟨i, .inr (w127430 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hw i))) h).ne⟩
  obtain ⟨r, hr⟩ := hsq i
  have heven := w888074 v (sub_ne_zero.2 (hz i)) (sub_ne_zero.2 (hw i)) hr
  have hzb := (w351330 v hp z i).1
  have hwb := (w351330 v hq w i).1
  omega

end w387988.w533159

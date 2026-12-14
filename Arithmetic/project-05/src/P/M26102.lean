module
public import P.M89310

@[expose] public section

namespace w387988.w206840

open Polynomial

theorem w933769 {M : ℕ → ℕ} (hM : Monotone M)
    (h : w792980 M) : w195117 fun r => (r + 1) * (M r + 1) := by
  intro r f hf hr w264725
  set L := M r + 1 with hL
  obtain ⟨e, d, rfl, hd⟩ := exists_sq_mul_squarefree f
  have he : e ≠ 0 := by rintro rfl; simp at hf
  have w579870 : d ≠ 0 := hd.ne_zero
  rw [natDegree_mul (pow_ne_zero _ he) w579870, natDegree_pow] at hr
  obtain ⟨j, hj, w150941⟩ : ∃ j < r + 1, ∀ i < L, e.eval ((j * L + i : ℕ) : ℚ) ≠ 0 := by
    by_contra hc
    push Not at hc
    choose! t ht ht' using hc
    have hinj : Set.InjOn (fun j => ((j * L + t j : ℕ) : ℚ)) (Finset.range (r + 1) : Set ℕ) := by
      intro a ha b hb hab
      have ha := ht a (by simpa using ha)
      have hb := ht b (by simpa using hb)
      have hab : a * L + t a = b * L + t b := Nat.cast_injective (R := ℚ) hab
      have := congrArg (· / L) hab
      simp only [mul_comm _ L, Nat.mul_add_div (show L > 0 by omega), Nat.div_eq_of_lt ha,
        Nat.div_eq_of_lt hb] at this
      simpa using this
    have := Finset.card_le_card_of_injOn (t := e.roots.toFinset) _
      (fun j hj => by
        simpa [he, -Nat.cast_add] using ht' j (by simpa using hj)) hinj
    have h2 := (Multiset.toFinset_card_le _).trans (card_roots' e)
    simp at this; omega
  have hsq : ∀ i < L, IsSquare (d.eval ((j * L + i : ℕ) : ℚ)) := fun i hi => by
    obtain ⟨y, hy⟩ := w264725 (j * L + i) (by nlinarith)
    have := w150941 i hi
    refine ⟨y / e.eval ((j * L + i : ℕ) : ℚ), ?_⟩
    rw [eval_mul, eval_pow] at hy
    field_simp
    linear_combination hy
  by_cases h0 : d.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h0
    obtain ⟨y, hy⟩ := hsq 0 (by omega)
    rw [eval_C] at hy
    exact hf ⟨e * C y, by rw [hy, C_mul]; ring⟩
  · have hs : (taylor ((j * L : ℕ) : ℚ) d).Separable := by
      have hp := PerfectField.separable_iff_squarefree.2 hd
      have hd' : derivative (taylor ((j * L : ℕ) : ℚ) d) =
          taylor ((j * L : ℕ) : ℚ) (derivative d) := by simp [taylor_apply, derivative_comp]
      rw [separable_def, hd']
      simpa using (separable_def d).mp hp |>.map (taylorAlgHom ((j * L : ℕ) : ℚ)).toRingHom
    refine h d.natDegree (by omega) _ hs (natDegree_taylor _ _) fun i hi => ?_
    have : M d.natDegree ≤ M r := hM (by omega)
    have := hsq i (by omega)
    rw [taylor_eval]
    convert this using 2
    push_cast; ring

end w387988.w206840

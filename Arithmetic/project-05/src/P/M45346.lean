module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w430892.w320174

theorem w131308 {M : Type} [AddCommGroup M] (f : Module.End ℤ M) (H : AddSubgroup M)
    (hH : ∀ b, b ∈ H ↔ f b ∈ H) {Φ : Polynomial ℤ} (hΦ : Φ ≠ 0) :
    ∃ Ψ : Polynomial ℤ, 1 ≤ Ψ.natDegree ∧ Ψ.coeff 0 ≠ 0 ∧ ∀ t, Polynomial.aeval f Φ t ∈ H →
      Polynomial.aeval f Ψ t ∈ H := by
  classical
  obtain ⟨Φ', w076390, w392499⟩ := Φ.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hΦ 0
  simp only [map_zero, sub_zero] at w076390 w392499
  have h0 : Φ'.coeff 0 ≠ 0 := fun h => w392499 (Polynomial.X_dvd_iff.mpr h)
  have w462571 : ∀ (k : ℕ) (b : M), (f ^ k) b ∈ H → b ∈ H := by
    intro k
    induction k with
    | zero => intro b hb; simpa using hb
    | succ k ih =>
      intro b hb
      rw [pow_succ', Module.End.mul_apply] at hb
      exact ih b ((hH _).mpr hb)
  have w763155 : Φ' ≠ 0 := fun h => h0 (by simp [h])
  refine ⟨(Polynomial.X + Polynomial.C 1) * Φ', ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero 1) w763155, Polynomial.natDegree_X_add_C]
    omega
  · simpa [Polynomial.mul_coeff_zero] using h0
  · intro t ht
    rw [w076390, map_mul, map_pow, Polynomial.aeval_X, Module.End.mul_apply] at ht
    have hw := w462571 _ _ ht
    rw [map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_one, Module.End.mul_apply,
      LinearMap.add_apply, Module.End.one_apply]
    exact H.add_mem ((hH _).mp hw) hw

def w573890 (Ψ : Polynomial ℤ) (p : ℕ) : Matrix (Fin Ψ.natDegree × Fin p) (Fin Ψ.natDegree × Fin p) ℚ :=
  fun i i' => if i.2 = i'.2 then
    (if (i.1 : ℕ) + 1 < Ψ.natDegree then (if (i'.1 : ℕ) = i.1 + 1 then 1 else 0)
      else -((Ψ.coeff i'.1 : ℚ) / Ψ.leadingCoeff)) else 0

theorem w027152 {L : Type} [Field L] [CharZero L] (Ψ : Polynomial ℤ) (p : ℕ)
    (u : Fin Ψ.natDegree × Fin p → L) (i : Fin Ψ.natDegree × Fin p) :
    ((w573890 Ψ p).map (algebraMap ℚ L)).mulVec u i = if h : (i.1 : ℕ) + 1 < Ψ.natDegree then u (⟨i.1 + 1, h⟩, i.2)
      else -(∑ i' : Fin Ψ.natDegree, (Ψ.coeff i' : L) * u (i', i.2)) / (Ψ.leadingCoeff : L) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w573890, Fintype.sum_prod_type]
  simp only [apply_ite (algebraMap ℚ L), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases h : (i.1 : ℕ) + 1 < Ψ.natDegree
  · rw [dif_pos h, Finset.sum_eq_single ⟨(i.1 : ℕ) + 1, h⟩]
    · simp [h]
    · intro b _ hb
      have hb' : (b : ℕ) ≠ i.1 + 1 := fun e => hb (Fin.ext e)
      simp [h, hb']
    · simp
  · rw [dif_neg h]
    simp only [h, if_false, map_neg, map_div₀, map_intCast]
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem w598844 {Ψ : Polynomial ℤ} (p : ℕ) (h0 : Ψ.coeff 0 ≠ 0) : IsUnit (w573890 Ψ p) := by
  classical
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have w428092 : (w573890 Ψ p).map (algebraMap ℚ ℚ) = w573890 Ψ p := by
    ext i j
    simp
  have hl : (Ψ.leadingCoeff : ℚ) ≠ 0 := by
    have hΨ : Ψ ≠ 0 := fun h => h0 (by simp [h])
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hΨ
  have key : ∀ u, (w573890 Ψ p).mulVec u = 0 → u = 0 := by
    intro u hu
    have w908846 : ∀ i : Fin Ψ.natDegree × Fin p,
        (if h : (i.1 : ℕ) + 1 < Ψ.natDegree then u (⟨i.1 + 1, h⟩, i.2)
          else -(∑ i' : Fin Ψ.natDegree, (Ψ.coeff i' : ℚ) * u (i', i.2)) / (Ψ.leadingCoeff : ℚ)) = 0 := by
      intro i
      rw [← w027152 (L := ℚ), w428092, hu, Pi.zero_apply]
    have w974735 : ∀ (j : Fin Ψ.natDegree) (b : Fin p), 0 < (j : ℕ) → u (j, b) = 0 := by
      intro j b hj
      have hlt : (j : ℕ) - 1 < Ψ.natDegree := by omega
      have hr := w908846 (⟨(j : ℕ) - 1, hlt⟩, b)
      split_ifs at hr with h'
      · have e : (⟨((⟨(j : ℕ) - 1, hlt⟩ : Fin Ψ.natDegree) : ℕ) + 1, h'⟩ : Fin Ψ.natDegree) = j :=
          Fin.ext (by show (j : ℕ) - 1 + 1 = j; omega)
        rw [e] at hr
        exact hr
      · exact absurd (show (j : ℕ) - 1 + 1 < Ψ.natDegree by omega) h'
    funext x
    obtain ⟨j, b⟩ := x
    show u (j, b) = 0
    by_cases hj : (j : ℕ) = 0
    · have hd : 0 < Ψ.natDegree := lt_of_le_of_lt (Nat.zero_le _) j.2
      have hr := w908846 (⟨Ψ.natDegree - 1, by omega⟩, b)
      split_ifs at hr with h'
      · exact absurd h' (show ¬ (Ψ.natDegree - 1 + 1 < Ψ.natDegree) by omega)
      · rw [neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hl,
          Finset.sum_eq_single ⟨0, hd⟩] at hr
        · have hj' : j = ⟨0, hd⟩ := Fin.ext hj
          subst hj'
          rcases mul_eq_zero.mp hr with h | h
          · exact absurd (by exact_mod_cast h) h0
          · exact h
        · intro c _ hc
          rw [w974735 c b (Nat.pos_of_ne_zero fun e => hc (Fin.ext e)), mul_zero]
        · simp
    · exact w974735 j b (Nat.pos_of_ne_zero hj)
  intro v w hvw
  have hz := key (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self])
  exact sub_eq_zero.mp hz

end w387988.w430892.w320174

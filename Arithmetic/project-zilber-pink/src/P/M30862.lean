module
public import P.M10891
public import P.M51405

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

def w066951 {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) : Matrix (Fin q) (Fin e) O :=
  fun i j => (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ)

theorem w695521 {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) :
    w066951 P u q e = tov129527 (w357466 P 0 q e) * w741098 !![(1 : O), u; 0, 1] e := by
  ext i j
  have h := congrFun (congrFun (w911748 (A := O) !![(1 : O), u; 0, 1]
    ((P : O) * ((i : ℕ) : O), 1) e) ()) j
  simp only [w781849, Matrix.mul_apply, one_pow, mul_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    one_mul, zero_mul, zero_add] at h
  change (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ) =
    ∑ k, ((w357466 P 0 q e i k : ℤ) : O) * w741098 !![(1 : O), u; 0, 1] e k j
  rw [add_comm, ← h]
  simp [w357466]

theorem w406318 {O : Type} [CommRing O] (P : ℕ) (hP : P.Prime) (u : O) {q : ℕ} (hq : 1 ≤ q)
    (e : ℕ) :
    ∃ (w167535 : Matrix (Fin q) (Fin e) O) (V L : Matrix (Fin q) (Fin q) ℤ),
      w066951 P u q e = tov129527 V * w167535 ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : O) ∣ w167535 i j -
        (tov129527 (trunc ℤ q e) * w741098 !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  obtain ⟨w280624, V, L, h1, h2, h3, h4⟩ := w883580.w565020 P hP 0 hq e
  refine ⟨tov129527 w280624 * w741098 !![(1 : O), u; 0, 1] e, V, L, ?_, h2, ?_, h4⟩
  · rw [w695521, h1]
    have hm : tov129527 (V * w280624) = (tov129527 V : Matrix (Fin q) (Fin q) O) * tov129527 w280624 :=
      Matrix.map_mul (f := Int.castRingHom O)
    rw [hm]
    exact Matrix.mul_assoc _ _ _
  · intro i j
    change (P : O) ∣ (∑ k, tov129527 w280624 i k * w741098 !![(1 : O), u; 0, 1] e k j) -
      ∑ k, tov129527 (trunc ℤ q e) i k * w741098 !![(1 : O), u; 0, 1] e k j
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← sub_mul]
    apply Dvd.dvd.mul_right
    have hF : w741098 !![(1 : ℤ), 0; 0, 1] e = 1 := by
      rw [← Matrix.one_fin_two]
      exact w593872 e
    have w977972 : (P : ℤ) ∣ w280624 i k - trunc ℤ q e i k := by
      have h5 := h3 i k
      rw [hF] at h5
      have w911673 : (trunc ℤ q e * (1 : Matrix (Fin e) (Fin e) ℤ)) = trunc ℤ q e := Matrix.mul_one _
      rwa [w911673] at h5
    obtain ⟨c, hc⟩ := w977972
    refine ⟨(c : O), ?_⟩
    simp only [tov129527, Matrix.map_apply, Int.coe_castRingHom]
    rw [← Int.cast_sub, hc]
    push_cast
    ring

end w883580.Field

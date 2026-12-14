module
public import P.M57794
public import P.M85138

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace w920300.v493898.w704916.w902066

open w357961 w883580 w883580.Field w920300.v493898.w704916
open w357961.w904492.w175413 (val w772498 v939105 w994723 w261051 w720371 w628479)

section Subst

variable {A : Type} [CommRing A]

theorem w568359 {ι : Type} (s : Finset ι) (p : A × A) (f : ι → A[X]) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    val p (∑ i ∈ s, n i) (∏ i ∈ s, f i) = ∏ i ∈ s, val p (n i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w772498]
  | @insert a s ha ih =>
    have w220781 : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
      (Polynomial.natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      v939105 p (hf a (Finset.mem_insert_self a s)) w220781,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem w751522 {e : ℕ} (he : 0 < e) (F : A[X]) (a c : A[X]) :
    ∑ j : Fin e, C (F.coeff j) * (a ^ (j : ℕ) * c ^ (e - 1 - j)) = val (a, c) (e - 1) (F.map C) := by
  rw [w772498]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem w281564 (γ g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val (w904492.w881701 γ 0, w904492.w881701 γ 1) n ((w904492.w881701 g i ^ n).map C) = w904492.w881701 (g * γ) i ^ n := by
  rw [Polynomial.map_pow, w720371, w994723, w261051]
  simp [Matrix.map_apply]

end Subst

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

def w827376 (E : h.w555175 k) (b : ℕ) (v : Fin k) : (𝓞 L)[X] :=
  ∏ w ∈ Finset.univ.erase v, w904492.w881701 (E.w858857 w * (E.w858857 v)⁻¹) 0 ^ (2 * b)

def w289933 (E : h.w555175 k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  Matrix.of fun p p' => if p.1 = p'.1 then w904492.w165934 (w827376 E b p.1) (2 * b) (2 * b) p.2 p'.2 else 0

theorem w318192 (E : h.w555175 k) (v : Fin k) : E.w858857 v * (E.w858857 v)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [E.one v]; exact isUnit_one)

theorem w825689 (E : h.w555175 k) (b : ℕ) : v042171 E b * v024928 E b = w289933 E b := by
  refine Matrix.ext fun p p' => ?_
  obtain ⟨v, i⟩ := p
  obtain ⟨v', i'⟩ := p'
  have hb : 0 < b := by have := i.2; omega
  have hk : 0 < k := Fin.pos v
  have he : 0 < w779527 k b := by unfold w779527; positivity
  have hsum : (v042171 E b * v024928 E b) (v, i) (v', i') =
      (∑ j : Fin (w779527 k b), C ((w282760 E v' ^ (i' : ℕ) * w609557 E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', w282760 E w ^ (2 * b)).coeff j) *
        (w904492.w881701 (E.w858857 v)⁻¹ 0 ^ (j : ℕ) * w904492.w881701 (E.w858857 v)⁻¹ 1 ^ (w779527 k b - 1 - j))).coeff i := by
    simp only [Matrix.mul_apply, v042171, v024928, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have w795580 : w779527 k b - 1 = ((i' : ℕ) + (2 * b - 1 - i')) + ∑ w ∈ Finset.univ.erase v', 2 * b := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    unfold w779527
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hi := i'.2
    have h2 : 2 * (k' + 1) * b = (k' + 1 - 1) * (2 * b) + 2 * b := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h2]
    generalize (k' + 1 - 1) * (2 * b) = M
    omega
  have w428092 : (w282760 E v' ^ (i' : ℕ) * w609557 E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', w282760 E w ^ (2 * b)).map C =
      ((w904492.w881701 (E.w858857 v') 0 ^ (i' : ℕ)).map C * (w904492.w881701 (E.w858857 v') 1 ^ (2 * b - 1 - i')).map C) *
        ∏ w ∈ Finset.univ.erase v', (w904492.w881701 (E.w858857 w) 0 ^ (2 * b)).map C := by
    simp only [w282760, w609557, Polynomial.map_mul, Polynomial.map_prod]
  have w110546 : ((w904492.w881701 (E.w858857 v') 0 ^ (i' : ℕ)).map C).natDegree ≤ i' :=
    Polynomial.natDegree_map_le.trans (w628479 _ _ _)
  have w469865 : ((w904492.w881701 (E.w858857 v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ 2 * b - 1 - i' :=
    Polynomial.natDegree_map_le.trans (w628479 _ _ _)
  have w999239 : ∀ w ∈ Finset.univ.erase v', ((w904492.w881701 (E.w858857 w) 0 ^ (2 * b)).map C).natDegree ≤ 2 * b :=
    fun w _ => Polynomial.natDegree_map_le.trans (w628479 _ _ _)
  have w352185 : ((w904492.w881701 (E.w858857 v') 0 ^ (i' : ℕ)).map C *
      (w904492.w881701 (E.w858857 v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ (i' : ℕ) + (2 * b - 1 - i') :=
    Polynomial.natDegree_mul_le.trans (add_le_add w110546 w469865)
  have w780940 : (∏ w ∈ Finset.univ.erase v', (w904492.w881701 (E.w858857 w) 0 ^ (2 * b)).map C).natDegree ≤
      ∑ w ∈ Finset.univ.erase v', 2 * b :=
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum w999239)
  have w107972 := w751522 he (w282760 E v' ^ (i' : ℕ) * w609557 E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', w282760 E w ^ (2 * b)) (w904492.w881701 (E.w858857 v)⁻¹ 0) (w904492.w881701 (E.w858857 v)⁻¹ 1)
  have w356534 : val (w904492.w881701 (E.w858857 v)⁻¹ 0, w904492.w881701 (E.w858857 v)⁻¹ 1) (w779527 k b - 1)
      ((w282760 E v' ^ (i' : ℕ) * w609557 E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', w282760 E w ^ (2 * b)).map C) =
      w904492.w881701 (E.w858857 v' * (E.w858857 v)⁻¹) 0 ^ (i' : ℕ) * w904492.w881701 (E.w858857 v' * (E.w858857 v)⁻¹) 1 ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', w904492.w881701 (E.w858857 w * (E.w858857 v)⁻¹) 0 ^ (2 * b) := by
    rw [w428092, w795580, v939105 _ w352185 w780940, v939105 _ w110546 w469865, w568359 _ _ _ _ w999239]
    simp only [w281564]
  rw [hsum, w107972, w356534]
  have hX : w904492.w881701 (E.w858857 v * (E.w858857 v)⁻¹) 0 = X := by
    rw [w318192]; simp [w904492.w881701]
  by_cases w573381 : v = v'
  · subst w573381
    have h1 : w904492.w881701 (E.w858857 v * (E.w858857 v)⁻¹) 1 = 1 := by
      rw [w318192]; simp [w904492.w881701]
    rw [hX, h1, one_pow, mul_one]
    simp only [w289933, Matrix.of_apply, if_true, w904492.w165934, w827376]
    rw [mul_comm]
  · have hmem : v ∈ Finset.univ.erase v' := Finset.mem_erase.mpr ⟨w573381, Finset.mem_univ _⟩
    have hdvd : (X : (𝓞 L)[X]) ^ (2 * b) ∣ ∏ w ∈ Finset.univ.erase v',
        w904492.w881701 (E.w858857 w * (E.w858857 v)⁻¹) 0 ^ (2 * b) := by
      have := Finset.dvd_prod_of_mem (fun w => w904492.w881701 (E.w858857 w * (E.w858857 v)⁻¹) 0 ^ (2 * b)) hmem
      simpa only [hX] using this
    have h0 := Polynomial.X_pow_dvd_iff.mp (Dvd.dvd.mul_left hdvd
      (w904492.w881701 (E.w858857 v' * (E.w858857 v)⁻¹) 0 ^ (i' : ℕ) * w904492.w881701 (E.w858857 v' * (E.w858857 v)⁻¹) 1 ^ (2 * b - 1 - i')))
      i i.2
    rw [h0]
    simp [w289933, w573381]

theorem w775950 (E : h.w555175 k) (v w : Fin k) :
    (E.w858857 w * (E.w858857 v)⁻¹) 0 1 = E.w858857 w 0 1 * E.w858857 v 0 0 - E.w858857 w 0 0 * E.w858857 v 0 1 := by
  rw [Matrix.inv_def, E.one v, Ring.inverse_one, one_smul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two]
  simp
  ring

theorem w549652 (E : h.w555175 k) (b : ℕ) (v : Fin k) : (w827376 E b v).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, w827376, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
  rw [Polynomial.eval_pow]
  refine pow_ne_zero _ ?_
  have hw' : w ≠ v := Finset.ne_of_mem_erase hw
  have hc : ∀ u i j, E.g u i j = ((E.w858857 u i j : 𝓞 L) : L) := fun u i j => by rw [E.cast u]; rfl
  simp only [w904492.w881701, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_add]
  rw [w775950]
  intro h0
  apply E.w560302 hw'
  rw [hc, hc, hc, hc]
  exact_mod_cast (show E.w858857 w 0 0 * E.w858857 v 0 1 = E.w858857 w 0 1 * E.w858857 v 0 0 by linear_combination -h0)

end w920300.v493898.w704916.w902066

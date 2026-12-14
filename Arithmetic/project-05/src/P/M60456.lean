import P.M67267

noncomputable section
namespace w439130.v861911.w428741
open NumberField Height MvPolynomial Module

namespace w681698

theorem w940624 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (p : Polynomial F)
    (hp : ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (w581994 : Fin m → Fin r → Fin (w036954 r n + 1))
        (w270753 : Fin m → (Fin r → Fin (w177551 r n + 1)) × Fin (w177551 r n + 1)), m ≤ w110606 r n ∧
        (p.coeff k = ((w062603 f j (w177551 r n) (w036954 r n)).submatrix w581994 w270753).det ∨
          p.coeff k = -((w062603 f j (w177551 r n) (w036954 r n)).submatrix w581994 w270753).det))
    (x : ℝ) (hx : 0 ≤ x)
    (w346771 : ∀ (m : ℕ) (w581994 : Fin m → Fin r → Fin (w036954 r n + 1))
      (w270753 : Fin m → (Fin r → Fin (w177551 r n + 1)) × Fin (w177551 r n + 1)), m ≤ w110606 r n →
      v ((w062603 f j (w177551 r n) (w036954 r n)).submatrix w581994 w270753).det ≤ x) (k : ℕ) :
    v (p.coeff k) ≤ x := by
  rcases hp k with h | ⟨m, w581994, w270753, hm, h | h⟩
  · rw [h, map_zero]
    exact hx
  · rw [h]
    exact w346771 m w581994 w270753 hm
  · rw [h, AbsoluteValue.map_neg]
    exact w346771 m w581994 w270753 hm

theorem w113557 {r n : ℕ} (hn : 1 ≤ n) : 1 ≤ w086699 r n := by
  have w908846 : 0 < w110606 r n := by unfold w110606; positivity
  have heq : 0 < w492694 n := by unfold w492694; positivity
  unfold w086699
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem w158395 (F : Type) [Field F] [NumberField F] : logHeight ![(1 : F), 1] = 0 := by
  have h : ![(1 : F), 1] = 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h, logHeight_one]

end w681698

open w681698 in
theorem w581916 : w681698 := by
  intro w871936 w498103 hCoeff w655704 w874694 hRoot w422377 w313416 w505907 hLog w630733 κ τ F _ _ _ _ _ _ c z n S s hcard hzs hc hD
  set r := Fintype.card {t // t ≠ s} with hr
  let e : Fin r ≃ {t // t ≠ s} := (Fintype.equivFin _).symm
  have w065057 : r + 1 = Fintype.card τ := by
    rw [hr, Fintype.card_subtype_compl (fun t => t = s), Fintype.card_subtype_eq]
    have : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  have w147330 : Fintype.card τ ≤ n := by
    rw [Fintype.card_sum] at hcard
    omega
  have hrn : r + 1 ≤ n := by omega
  have hn : 1 ≤ n := by omega
  set f := w659361 c s e S.R
  set a : Fin r → F := fun i => z (e i).1
  obtain ⟨w579418, w083319⟩ := w871936 κ τ F c z n S s r e hzs hD
  have w795580 := w498103 κ τ F c z n S s r e hD
  set d : ℝ := (finrank ℚ F : ℝ)
  set A : ℝ := (w086699 r n : ℝ) with hA
  set E : ℕ := w664125 r n
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast w113557 hn
  have w895902 := w313416 F κ c hc
  have w721131 : ∀ i : Fin r, logHeight ![a i, 1] ≤ d * Real.log A + E * logHeight c + d * Real.log 2 := by
    intro i
    obtain ⟨p, hp0, hpa, hpc⟩ := w655704 F r n f a i hn w795580 w579418 w083319
    have w432456 := hRoot F p (a i) hp0 hpa
    have hloc := w422377 F (Fin (p.natDegree + 1)) κ (fun k => p.coeff k) c A E hA1
      (fun v _ k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        refine w940624 v f i p hpc _ (by positivity) (fun m w581994 w270753 hm => ?_) k
        exact (w874694 F v r n f i _ hn hB w795580
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m w581994 w270753 hm).1)
      (fun v w573381 k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        have hna : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v w573381
        refine w940624 v f i p hpc _ (by positivity) (fun m w581994 w270753 hm => ?_) k
        exact (w874694 F v r n f i _ hn hB w795580
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m w581994 w270753 hm).2 hna
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).2 hna))
    rw [w895902] at hloc
    linarith
  have hsum : logHeight z ≤ ∑ i : Fin r, logHeight ![a i, 1] := by
    refine (w505907 F τ z s hzs).trans (le_of_eq ?_)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hzs, w158395, zero_add]
    exact (Equiv.sum_comp e (fun t : {t // t ≠ s} => logHeight ![z t.1, 1])).symm
  have hsum' : logHeight z ≤ r * (d * Real.log A + E * logHeight c + d * Real.log 2) := by
    refine hsum.trans ?_
    refine (Finset.sum_le_sum fun i _ => w721131 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w826553 := hLog r n hn hrn
  obtain ⟨w821773, w221389⟩ := w630733 n r hn hrn
  set L : ℕ := w110606 r n * (r * (w036954 r n + 1)) + r * w177551 r n * w110606 r n * (2 * n * (n + 1))
  have w902090 : (r : ℝ) * E ≤ w724329 n := by exact_mod_cast w821773
  have w633129 : (r : ℝ) * (L + 1) ≤ w724329 n := by exact_mod_cast w221389
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have w579870 : 0 ≤ d := by positivity
  have w767044 : 0 ≤ logHeight c := logHeight_nonneg c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h1 : d * Real.log A ≤ d * L := mul_le_mul_of_nonneg_left (by rw [hA]; exact w826553) w579870
  have h2 : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left w203211 w579870
  have h3 : (r : ℝ) * (d * Real.log A) ≤ r * (d * L) := mul_le_mul_of_nonneg_left h1 hr0
  have h4 : (r : ℝ) * (d * Real.log 2) ≤ r * (d * 1) := mul_le_mul_of_nonneg_left h2 hr0
  have h5 : (r : ℝ) * (L + 1) * d ≤ w724329 n * d := mul_le_mul_of_nonneg_right w633129 w579870
  have w911673 : (r : ℝ) * E * logHeight c ≤ w724329 n * logHeight c := mul_le_mul_of_nonneg_right w902090 w767044
  nlinarith

end w439130.v861911.w428741

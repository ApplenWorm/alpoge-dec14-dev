module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w430892.w687076
open Polynomial

private lemma w961570 (p : ℤ[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, neg_pow, ← mul_assoc,
      show (-1 : ℤ[X]) ^ k = C ((-1) ^ k) by simp, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma w707336 (P : ℤ[X]) :
    expand ℤ 2 (contract 2 (P * P.comp (-X))) = P * P.comp (-X) := by
  ext n
  rw [coeff_expand two_pos, coeff_contract two_ne_zero]
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · have hQ : (P * P.comp (-X)).comp (-X) = P * P.comp (-X) := by
      rw [mul_comp_neg_X, comp_neg_X_comp_neg_X, mul_comm]
    have hc := w961570 (P * P.comp (-X)) n
    rw [hQ, (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h)).neg_one_pow] at hc
    omega

private lemma w875735 {P : ℤ[X]} (hP : P.IsPrimitive) :
    (contract 2 (P * P.comp (-X))).IsPrimitive := by
  have hneg : (P.comp (-X)).IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd] at hP ⊢
    rintro r ⟨q, hq⟩
    refine hP r ⟨q.comp (-X), ?_⟩
    rw [← comp_neg_X_comp_neg_X P, hq, mul_comp, C_comp]
  have w728137 : (expand ℤ 2 (contract 2 (P * P.comp (-X)))).IsPrimitive := by
    rw [w707336]
    exact hP.mul hneg
  rw [isPrimitive_iff_isUnit_of_C_dvd] at w728137 ⊢
  rintro r ⟨q, hq⟩
  exact w728137 r ⟨expand ℤ 2 q, by rw [hq, map_mul, expand_C]⟩

private lemma w740100 (S : Multiset ℂ) :
    (S.map fun α => X - C α).prod * (S.map fun α => X - C α).prod.comp (-X) =
      C ((-1) ^ Multiset.card S) * expand ℂ 2 (S.map fun α => X - C (α ^ 2)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comp_neg_X, map_mul,
      sub_comp, X_comp, C_comp, map_sub, expand_X, expand_C]
    rw [pow_succ (-1 : ℂ) (Multiset.card S), map_mul, map_neg, map_one, map_pow C a 2]
    linear_combination (-(X - C a) * (X + C a)) * ih

private lemma w985841 (c : ℂ) (T : Multiset ℂ) :
    (C c * (T.map fun β => X - C β).prod).mahlerMeasure =
      ‖c‖ * (T.map fun β => max 1 ‖β‖).prod := by
  rw [mahlerMeasure_mul, mahlerMeasure_const, prod_mahlerMeasure_eq_mahlerMeasure_prod,
    Multiset.map_map]
  simp [mahlerMeasure_X_sub_C]

private lemma w767017 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : max 1 (x ^ n) = (max 1 x) ^ n := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ hx h), one_pow]

private lemma w903074 {P₀ : ℤ[X]} (hP₀ : P₀.IsPrimitive) {a : ℂ} {S : Multiset ℂ}
    (h₀ : P₀.map (Int.castRingHom ℂ) = C a * (S.map fun α => X - C α).prod) (t : ℕ) :
    ∃ P : ℤ[X], P.IsPrimitive ∧ ∃ c : ℂ, ‖c‖ = ‖a‖ ^ 2 ^ t ∧
      P.map (Int.castRingHom ℂ) = C c * ((S.map fun α => α ^ 2 ^ t).map fun β => X - C β).prod := by
  induction t with
  | zero => exact ⟨P₀, hP₀, a, by simp, by simp [h₀]⟩
  | succ t ih =>
    obtain ⟨P, hP, c, hc, hPc⟩ := ih
    refine ⟨contract 2 (P * P.comp (-X)), w875735 hP,
      c ^ 2 * (-1) ^ Multiset.card S, by
        rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one, hc, ← pow_mul,
          pow_succ], ?_⟩
    apply expand_injective (R := ℂ) two_pos
    have key := w740100 (S.map fun α => α ^ 2 ^ t)
    rw [Multiset.card_map] at key
    rw [← map_expand, w707336, Polynomial.map_mul, map_comp, hPc]
    simp only [Polynomial.map_neg, map_X, mul_comp_neg_X, C_comp, map_mul, expand_C]
    have hS : ((S.map fun α => α ^ 2 ^ t).map fun β => X - C (β ^ 2)) =
        (S.map fun α => α ^ 2 ^ (t + 1)).map fun β => X - C β := by
      rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun α _ => ?_
      simp only [Function.comp_apply, ← pow_mul, ← pow_succ]
    rw [hS] at key
    rw [map_pow C c 2]
    linear_combination (C c ^ 2) * key

private lemma w115270 {F ψ : ℤ[X]} {J : ℕ}
    (hdvd : F.map (Int.castRingHom ℚ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℚ)) :
    (((F.map (Int.castRingHom ℂ)).roots.map fun α => α ^ J).map fun β => X - C β).prod ∣
      (ψ.map (Int.castRingHom ℂ)) ^ Multiset.card (F.map (Int.castRingHom ℂ)).roots := by
  have hC : F.map (Int.castRingHom ℂ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℂ) := by
    have := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
    rwa [Polynomial.map_map, Polynomial.map_map,
      Subsingleton.elim ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at this
  rw [Multiset.map_map, ← Multiset.prod_replicate, ← Multiset.map_const']
  apply Multiset.prod_dvd_prod_of_dvd
  intro α hα
  rw [Function.comp_apply, dvd_iff_isRoot, IsRoot, ← expand_eval, ← map_expand]
  have hr : (F.map (Int.castRingHom ℂ)).eval α = 0 := (mem_roots'.mp hα).2
  have := eval_dvd (x := α) hC
  rwa [hr, zero_dvd_iff] at this

private lemma w387881 {P Q : ℤ[X]} (hP : P.IsPrimitive)
    (h : P.map (Int.castRingHom ℂ) ∣ Q.map (Int.castRingHom ℂ)) : P ∣ Q := by
  apply hP.dvd_of_fraction_map_dvd_fraction_map (K := ℚ)
  rw [← map_dvd_map' (algebraMap ℚ ℂ), Polynomial.map_map, Polynomial.map_map,
    Subsingleton.elim ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℂ)]
  exact h

private lemma w590834 (ψ : ℤ[X]) (n : ℕ) :
    ((ψ ^ n).map (Int.castRingHom ℂ)).mahlerMeasure =
      (ψ.map (Int.castRingHom ℂ)).mahlerMeasure ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Polynomial.map_mul, mahlerMeasure_mul, ih, pow_succ]

private lemma w503135 {P ψ : ℤ[X]} (hψ : ψ ≠ 0) {n : ℕ} (h : P ∣ ψ ^ n) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (ψ.map (Int.castRingHom ℂ)).mahlerMeasure ^ n := by
  obtain ⟨R, hR⟩ := h
  have w221876 : R ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n hψ (by simpa using hR)
  rw [← w590834, hR, Polynomial.map_mul, mahlerMeasure_mul]
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _) (one_le_mahlerMeasure_of_ne_zero w221876)

private lemma w909644 {ψ : ℤ[X]} {K E : ℕ} (w795580 : ψ.natDegree ≤ K)
    (hc : ∀ i, |ψ.coeff i| < 2 ^ E) : (ψ.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (K + E) := by
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  rw [Polynomial.sum_def]
  have hK : (K : ℝ) + 1 ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
  calc ∑ i ∈ (ψ.map (Int.castRingHom ℂ)).support, ‖(ψ.map (Int.castRingHom ℂ)).coeff i‖
      ≤ ∑ i ∈ Finset.range (K + 1), ‖(ψ.map (Int.castRingHom ℂ)).coeff i‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => norm_nonneg _)
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact (le_natDegree_of_mem_supp i hi).trans (natDegree_map_le.trans w795580)
    _ ≤ ∑ _i ∈ Finset.range (K + 1), (2 : ℝ) ^ E := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [coeff_map, eq_intCast, Complex.norm_intCast]
        exact_mod_cast (hc i).le
    _ = ((K : ℝ) + 1) * 2 ^ E := by simp
    _ ≤ 2 ^ K * 2 ^ E := by gcongr
    _ = 2 ^ (K + E) := (pow_add _ _ _).symm

private lemma w187867 (l : List ℤ[X]) {K M : ℕ}
    (h : ∀ P ∈ l, P.natDegree ≤ K ∧ (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ M) :
    l.prod.natDegree ≤ l.length * K ∧
      (l.prod.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (l.length * M) := by
  induction l with
  | nil => simp
  | cons P l ih =>
    obtain ⟨w102495, w728601⟩ := ih fun Q hQ => h Q (List.mem_cons_of_mem P hQ)
    obtain ⟨w513159, w022361⟩ := h P List.mem_cons_self
    rw [List.prod_cons, List.length_cons]
    refine ⟨(natDegree_mul_le.trans (add_le_add w513159 w102495)).trans
      (by rw [add_mul, one_mul, add_comm]), ?_⟩
    rw [Polynomial.map_mul, mahlerMeasure_mul, add_mul, one_mul, pow_add,
      mul_comm (2 ^ (l.length * M) : ℝ)]
    exact mul_le_mul w022361 w728601 (mahlerMeasure_nonneg _) (by positivity)

theorem w150680 {F : ℤ[X]} (hF : F.IsPrimitive) {K C₀ : ℕ}
    (h : ∀ J : ℕ, 0 < J → ∃ ψ : ℤ[X], ψ ≠ 0 ∧ ψ.natDegree ≤ K ∧
      (∀ i, |ψ.coeff i| < 2 ^ (K * J + C₀)) ∧
      F.map (Int.castRingHom ℚ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℚ)) :
    F.natDegree ≤ K ∧ (F.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (1 + K * K) := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := (Int.castRingHom ℚ).injective_int
  have w795580 : F.natDegree ≤ K := by
    obtain ⟨ψ, hψ, w404947, -, hdvd⟩ := h 1 one_pos
    rw [expand_one] at hdvd
    have := natDegree_le_of_dvd hdvd ((Polynomial.map_ne_zero_iff hinj).mpr hψ)
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj] at this
    exact this.trans w404947
  refine ⟨w795580, ?_⟩
  have hcard : Multiset.card (F.map (Int.castRingHom ℂ)).roots = F.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
  have hfac := (C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F.map (Int.castRingHom ℂ)))).symm
  have ha : (F.map (Int.castRingHom ℂ)).leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero, Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int]
    exact hF.ne_zero
  set J := 2 ^ (F.natDegree * (K + C₀)) with w094489
  have w513829 : 0 < J := by positivity
  have htJ : F.natDegree * (K + C₀) ≤ J := Nat.lt_two_pow_self.le
  obtain ⟨ψ, hψ, w404947, w363611, hdvd⟩ := h J w513829
  obtain ⟨P, hP, c, hc, hPc⟩ := w903074 hF hfac (F.natDegree * (K + C₀))
  rw [← w094489] at hc hPc
  have w432594 : (P.map (Int.castRingHom ℂ)).mahlerMeasure =
      (F.map (Int.castRingHom ℂ)).mahlerMeasure ^ J := by
    rw [hPc, w985841, Multiset.map_map, hc,
      mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_pow, ← Multiset.prod_map_pow]
    congr 2
    refine Multiset.map_congr rfl fun α _ => ?_
    rw [Function.comp_apply, norm_pow, w767017 (norm_nonneg α)]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero, eq_comm] at hc
    exact ha (norm_eq_zero.mp (pow_eq_zero_iff w513829.ne' |>.mp hc))
  have w053107 : P ∣ ψ ^ F.natDegree := by
    apply w387881 hP
    rw [hPc, (isUnit_C.mpr (Ne.isUnit hc0)).mul_left_dvd, Polynomial.map_pow, ← hcard]
    exact w115270 hdvd
  have h3 : (F.map (Int.castRingHom ℂ)).mahlerMeasure ^ J ≤
      ((2 : ℝ) ^ (1 + F.natDegree * K)) ^ J := by
    rw [← w432594]
    calc (P.map (Int.castRingHom ℂ)).mahlerMeasure
        ≤ (ψ.map (Int.castRingHom ℂ)).mahlerMeasure ^ F.natDegree :=
          w503135 hψ w053107
      _ ≤ ((2 : ℝ) ^ (K + (K * J + C₀))) ^ F.natDegree :=
          pow_le_pow_left₀ (mahlerMeasure_nonneg _) (w909644 w404947 w363611) _
      _ = 2 ^ (F.natDegree * (K + C₀) + J * (F.natDegree * K)) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (J + J * (F.natDegree * K)) := pow_le_pow_right₀ one_le_two (by omega)
      _ = ((2 : ℝ) ^ (1 + F.natDegree * K)) ^ J := by rw [← pow_mul]; ring_nf
  refine ((pow_le_pow_iff_left₀ (mahlerMeasure_nonneg _) (by positivity) w513829.ne').mp h3).trans ?_
  exact pow_le_pow_right₀ one_le_two (by gcongr)

theorem w940082 (l : List ℤ[X]) {L K M : ℕ} (hl : l.length ≤ L)
    (h : ∀ P ∈ l, P.natDegree ≤ K ∧ (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ M) :
    l.prod.natDegree ≤ L * K ∧ ∀ i, (l.prod.coeff i).natAbs ≤ 2 ^ (L * K + L * M) := by
  obtain ⟨w795580, hM⟩ := w187867 l h
  have w244574 : l.prod.natDegree ≤ L * K := w795580.trans (Nat.mul_le_mul_right K hl)
  refine ⟨w244574, fun i => ?_⟩
  have hML : (l.prod.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (L * M) :=
    hM.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right M hl))
  have hch : ((l.prod.map (Int.castRingHom ℂ)).natDegree.choose i : ℝ) ≤ 2 ^ (L * K) := by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    exact_mod_cast (Nat.choose_le_two_pow _ i).trans (Nat.pow_le_pow_right two_pos w244574)
  have key := norm_coeff_le_choose_mul_mahlerMeasure i (l.prod.map (Int.castRingHom ℂ))
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at key
  have : (|(l.prod.coeff i : ℝ)|) ≤ 2 ^ (L * K + L * M) := by
    rw [pow_add]
    exact key.trans (mul_le_mul hch hML (mahlerMeasure_nonneg _) (by positivity))
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
  exact_mod_cast this

end w387988.w430892.w687076

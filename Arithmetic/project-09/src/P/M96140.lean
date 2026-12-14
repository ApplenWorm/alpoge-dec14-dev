module
public import P.M80055

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.w075803
open Polynomial NumberField Height Module

namespace w279831

variable {K : Type} [Field K]

theorem w736641 (v : AbsoluteValue K ℝ) {c : ℝ} (hc : 1 ≤ c)
    (w573381 : ∀ a b, v (a - b) ≤ c * max (v a) (v b)) {M : ℕ} (e : Fin M → K) (i : ℕ) :
    v ((∏ j, (X - C (e j))).coeff i) ≤ c ^ M * ∏ j, max (v (e j)) 1 := by
  induction M generalizing i with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, coeff_one, pow_zero, mul_one]
    split_ifs <;> simp
  | succ M ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_sub, pow_succ]
    set p := ∏ j : Fin M, (X - C (e j.castSucc))
    set a := e (Fin.last M)
    set B := c ^ M * ∏ j : Fin M, max (v (e j.castSucc)) 1
    have hB : ∀ k, v (p.coeff k) ≤ B := ih (fun j => e j.castSucc)
    have hB0 : 0 ≤ B := by
      have : 0 ≤ c := by linarith
      positivity
    have ha : 1 ≤ max (v a) 1 := le_max_right _ _
    have hshift : v ((p * X).coeff i) ≤ B := by
      rcases i with _ | i
      · simp [hB0]
      · simpa [coeff_mul_X] using hB i
    have w800715 : v ((p * C a).coeff i) ≤ B * max (v a) 1 := by
      rw [coeff_mul_C, map_mul]
      exact mul_le_mul (hB i) (le_max_left _ _) (v.nonneg _) hB0
    rw [coeff_sub]
    calc v ((p * X).coeff i - (p * C a).coeff i)
        ≤ c * max (v ((p * X).coeff i)) (v ((p * C a).coeff i)) := w573381 _ _
      _ ≤ c * (B * max (v a) 1) := by
          gcongr
          exact max_le (hshift.trans (le_mul_of_one_le_right hB0 ha)) w800715
      _ = c ^ M * c * ((∏ j : Fin M, max (v (e j.castSucc)) 1) * max (v a) 1) := by ring

theorem w557427 (v : AbsoluteValue K ℝ) {M : ℕ} (e : Fin M → K) (i : ℕ) :
    max (v ((∏ j, (X - C (e j))).coeff i)) 1 ≤ 2 ^ M * ∏ j, max (v (e j)) 1 := by
  have w573381 : ∀ a b, v (a - b) ≤ 2 * max (v a) (v b) := fun a b => by
    have h := v.add_le a (-b)
    rw [← sub_eq_add_neg, map_neg_eq_map] at h
    linarith [le_max_left (v a) (v b), le_max_right (v a) (v b)]
  have h1 : 1 ≤ (2 : ℝ) ^ M * ∏ j, max (v (e j)) 1 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (Finset.one_le_prod₀ fun _ _ => le_max_right _ _)
  exact max_le (w736641 v one_le_two w573381 e i) h1

theorem w007088 {v : AbsoluteValue K ℝ} (hna : IsNonarchimedean v)
    {M : ℕ} (e : Fin M → K) (i : ℕ) :
    max (v ((∏ j, (X - C (e j))).coeff i)) 1 ≤ ∏ j, max (v (e j)) 1 := by
  have w573381 : ∀ a b, v (a - b) ≤ 1 * max (v a) (v b) := fun a b => by
    simpa [sub_eq_add_neg] using hna a (-b)
  have h := w736641 v le_rfl w573381 e i
  rw [one_pow, one_mul] at h
  exact max_le h (Finset.one_le_prod₀ fun _ _ => le_max_right _ _)

theorem w050081 [AdmissibleAbsValues K] (x : K) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦ max (v.val x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  · refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v w573381 => ?_
    simp only [Function.mem_mulSupport] at w573381 ⊢
    contrapose! w573381
    simp [w573381]

theorem w867948 [AdmissibleAbsValues K] {M : ℕ} (e : Fin M → K) (i : ℕ) :
    mulHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ((2 : ℝ) ^ M) ^ totalWeight K * ∏ j, mulHeight₁ (e j) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun j _ => w050081 (e j), ← Multiset.prod_map_prod, ← mul_assoc, ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity)
      fun v _ ↦ w557427 v e i
  · exact finprod_le_finprod₀ (w050081 _) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun j => w050081 (e j)) _) fun v ↦
      w007088 (AdmissibleAbsValues.isNonarchimedean _ v.prop) e i

end w279831

theorem w913095 : w279831 := by
  intro L _ _ M e i
  have h := w279831.w867948 e i
  rw [totalWeight_eq_finrank L] at h
  have hpos : ∀ j ∈ Finset.univ, mulHeight₁ (e j) ≠ 0 := fun j _ => mulHeight₁_ne_zero (e j)
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ M) ^ finrank ℚ L := by positivity
  have h3 := Real.log_le_log (mulHeight₁_pos ((∏ j, (X - C (e j))).coeff i)) h
  rw [Real.log_mul h2.ne' (Finset.prod_ne_zero_iff.mpr hpos), Real.log_prod hpos,
    Real.log_pow, Real.log_pow] at h3
  simp only [logHeight₁_eq_log_mulHeight₁]
  linarith

end w439130.w642147.Frame.w075803

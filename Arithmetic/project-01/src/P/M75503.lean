module
public import P.M19355

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open Height MvPolynomial Module NumberField w439130.V.w618655 w439130.V.w618655.w798481 w529970
open Fintype (card)

private lemma w566132 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (n : ℤ) :
    v (n : K) ≤ n.natAbs := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using v.apply_nat_le_self a

private lemma w269795 {K : Type*} [Field K] [CharZero K] [AdmissibleAbsValues K]
    {ι ι' : Type*} [Nonempty ι'] {B : ℕ} (p : ι' → MvPolynomial ι ℤ)
    (hp : ∀ j, ∑ s ∈ (p j).support, ((p j).coeff s).natAbs ≤ B) :
    mulHeightBound (fun j ↦ map (Int.castRingHom K) (p j)) ≤ (B : ℝ) ^ totalWeight K := by
  have hsupp (j : ι') : (map (Int.castRingHom K) (p j)).support = (p j).support :=
    support_map_of_injective _ Int.cast_injective
  have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s : (map (Int.castRingHom K) (p j)).support,
        v.val ((map (Int.castRingHom K) (p j)).coeff s)) 1 = 1 := by
    refine (iSup_congr fun j ↦ max_eq_right <| Real.iSup_le (fun s ↦ ?_) zero_le_one).trans
      ciSup_const
    simpa [coeff_map] using (AdmissibleAbsValues.isNonarchimedean _ v.prop).apply_intCast_le_one
      (by simp) v.val.map_one v.val.map_neg (n := (p j).coeff s)
  rw [mulHeightBound_eq, finprod_congr hnon, finprod_one, mul_one]
  calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ ↦ (B : ℝ)).prod := by
        refine Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ ↦ Real.iSup_nonneg fun _ ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
          fun v _ ↦ Real.iSup_le (fun j ↦ ?_) (by positivity)
        change ∑ s ∈ (map (Int.castRingHom K) (p j)).support,
          v ((map (Int.castRingHom K) (p j)).coeff s) ≤ _
        rw [hsupp]
        calc _ ≤ ∑ s ∈ (p j).support, (((p j).coeff s).natAbs : ℝ) :=
              Finset.sum_le_sum fun s _ ↦ by simpa [coeff_map] using w566132 v _
          _ ≤ B := by exact_mod_cast hp j
    _ = _ := by simp [totalWeight]

private lemma w645579 {g m M : ℕ} {ι κ : Type} [Finite ι] [Fintype κ]
    (f : κ → MvPolynomial ι ℤ) {B : ℕ} (hB : 1 ≤ B) (hκ : card κ ≤ g) (R : ℤ)
    (a : ι → κ → MvPolynomial ι ℤ) (hR : R ≠ 0)
    (ha : ∀ i k, (a i k).IsHomogeneous M ∧ ∑ s ∈ (a i k).support, ((a i k).coeff s).natAbs ≤ B)
    (hrel : ∀ i, ∑ k, a i k * f k = C R * X i ^ (M + m))
    (F : Type) [Field F] [NumberField F] (x : ι → F) :
    m * logHeight x ≤ logHeight (fun k ↦ aeval x (f k)) + ((g : ℝ) + Real.log B) * finrank ℚ F := by
  have w837082 : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB)
  have hC : (0 : ℝ) ≤ ((g : ℝ) + Real.log B) * finrank ℚ F :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) w837082) (Nat.cast_nonneg _)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [logHeight_zero, mul_zero]
    have : 0 ≤ logHeight (fun k ↦ aeval (0 : ι → F) (f k)) := by positivity
    linarith
  have w881007 (i : ι) : ∑ k, aeval x (a i k) * aeval x (f k) = R * x i ^ (M + m) := by
    simpa [map_sum] using congrArg (aeval x) (hrel i)
  have : Nonempty κ := by
    by_contra hκ'
    have : IsEmpty κ := not_nonempty_iff.mp hκ'
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h0 : (R : F) * x i ^ (M + m) = 0 := by simp [← w881007 i]
    exact hi (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hR)))
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  set q : ι × κ → MvPolynomial ι F := fun j ↦ map (Int.castRingHom F) (a j.1 j.2)
  have w745081 := logHeight_linearMap_apply_le (fun j : ι × κ ↦ (q j).eval x) fun k ↦ aeval x (f k)
  have w107972 : (fun i ↦ ∑ k, (q (i, k)).eval x * aeval x (f k)) = (R : F) • x ^ (M + m) := by
    ext i
    simp [q, eval_map, aeval_def, ← w881007 i]
  rw [w107972, logHeight_smul_eq_logHeight _ (by exact_mod_cast hR), logHeight_pow] at w745081
  have heval := logHeight_eval_le (fun j : ι × κ ↦ (ha j.1 j.2).1.map (Int.castRingHom F)) x
  have hbound : Real.log (max (mulHeightBound q) 1) ≤ totalWeight F * Real.log B := by
    have hB' := w269795 (K := F) (fun j : ι × κ ↦ a j.1 j.2) fun j ↦ (ha j.1 j.2).2
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (max_le hB' (one_le_pow₀ (by exact_mod_cast hB)))
  have w739757 : Real.log (Nat.card κ) ≤ g := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hκ
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have w880153 := mul_le_mul_of_nonneg_left w739757 (Nat.cast_nonneg (totalWeight F))
  rw [hw] at hbound w880153
  push_cast at w745081
  nlinarith

theorem w229209 : w023602 := by
  intro hN g m ι κ _ _ f hcard hf w432456 F _ _ x
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, logHeight_zero, mul_zero]
    positivity
  classical
  have hg : 1 ≤ g := by
    have := Fintype.card_pos (α := ι)
    omega
  obtain ⟨R, a, hR, ha, hrel⟩ := w205558 hN f hcard hι hf w432456
  have hB : 1 ≤ w630778 g := by
    unfold w630778 w575251
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hκ : card κ ≤ g := by omega
  have h := w645579 f hB hκ R a hR (fun i k ↦ ha i k) hrel F x
  have hc := w003697 g
  have hF : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hc hF
  push_cast at this ⊢
  linarith

end w439130.V.v817492

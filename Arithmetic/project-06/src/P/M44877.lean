module
public import P.M34581

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open NumberField Height MvPolynomial Module AdmissibleAbsValues
open Fintype (card)

namespace w788424

lemma w799126 {F : Type} [Field F] (v : AbsoluteValue F ℝ) (n : ℤ) : v n ≤ n.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using v.apply_nat_le_self k
  · simpa using v.apply_nat_le_self k

lemma w269795 {F ι κ : Type} [Field F] [AdmissibleAbsValues F] [Finite κ]
    (b : κ → MvPolynomial ι ℤ) (B : ℕ)
    (hb : ∀ j, ∑ s ∈ (b j).support, ((b j).coeff s).natAbs ≤ 2 ^ B) :
    mulHeightBound (fun j => map (algebraMap ℤ F) (b j)) ≤ ((2 : ℝ) ^ B) ^ totalWeight F := by
  rw [mulHeightBound_eq]
  refine (mul_le_mul ?_ ?_ ?_ (by positivity)).trans (mul_one _).le
  · refine (Multiset.prod_map_le_prod_map₀ _ (fun _ => (2 : ℝ) ^ B) ?_ ?_).trans ?_
    · intro v _
      exact Real.iSup_nonneg fun j => Finset.sum_nonneg fun _ _ => by positivity
    · intro v _
      refine Real.iSup_le (fun j => ?_) (by positivity)
      show ∑ s ∈ (map (algebraMap ℤ F) (b j)).support, v ((map (algebraMap ℤ F) (b j)).coeff s) ≤ _
      calc _ ≤ ∑ s ∈ (b j).support, v ((map (algebraMap ℤ F) (b j)).coeff s) :=
            Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _) fun _ _ _ => by positivity
        _ ≤ ∑ s ∈ (b j).support, (((b j).coeff s).natAbs : ℝ) := by
            refine Finset.sum_le_sum fun s _ => ?_
            simpa [coeff_map] using w799126 v ((b j).coeff s)
        _ ≤ _ := by exact_mod_cast hb j
    · simp [totalWeight]
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · simpa [Real.iSup_of_isEmpty] using finprod_zero_le_one
    · refine le_of_eq ((finprod_congr fun v => ?_).trans finprod_one)
      have h1 : ∀ j, (⨆ s : (map (algebraMap ℤ F) (b j)).support,
          v.1 ((map (algebraMap ℤ F) (b j)).coeff s)) ≤ 1 := fun j =>
        Real.iSup_le (fun s => by
          simpa [coeff_map] using (isNonarchimedean v.1 v.2).apply_intCast_le_one
            (map_zero_le v.1 1) (map_one v.1) (fun a => map_neg_eq_map v.1 a)
            (n := (b j).coeff s.1)) zero_le_one
      simp only [max_eq_right (h1 _), ciSup_const]
  · exact finprod_nonneg fun v => Real.iSup_nonneg fun j => le_max_of_le_right zero_le_one

lemma w723943 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g * 2 ^ G g ≤ G' g := by
  obtain ⟨⟨hmono, hG⟩, hG'⟩ := hL
  have w759487 : id ≤ G := fun n => (Nat.le_self_pow (by omega) n).trans
    ((Nat.pow_le_pow_left (by omega : n ≤ n + 2) _).trans (hG n))
  have hg : g ≤ G g := w759487 g
  have h2 : G g * 2 ^ G g ≤ G (G g) := by
    refine le_trans ?_ (hG (G g))
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      ((Nat.le_self_pow (by omega) _).trans (Nat.pow_le_pow_left (by omega) _))
  calc g * 2 ^ G g ≤ G g * 2 ^ G g := Nat.mul_le_mul_right _ hg
    _ ≤ G^[2] g := h2
    _ ≤ G^[97] (G^[2] g) := Function.id_le_iterate_of_id_le w759487 97 _
    _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
    _ ≤ G' g := hG' g

end w788424

open w788424 in
theorem w189232 : w856223 := by
  intro G G' hL hN g m ι κ _ _ f hg hf hz F _ _ x
  obtain ⟨M, R, a, hR, -, ha⟩ := hN g m ι κ f hg hf hz
  let q : ι × κ → MvPolynomial ι F := fun b => map (algebraMap ℤ F) (a b.1 b.2)
  let p : κ → MvPolynomial ι F := fun k => C ((R : F)⁻¹) * map (algebraMap ℤ F) (f k)
  have hq : ∀ b, (q b).IsHomogeneous M := fun b => ((ha b.1).1 b.2).1.map _
  have w221876 : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have h : ∀ i, ∑ k, (q (i, k)).eval x * (p k).eval x = x i ^ (M + m) := by
    intro i
    have hi := congrArg (aeval x) (ha i).2
    simp only [map_sum, map_mul, aeval_X, map_pow, map_natCast] at hi
    have e : ∀ P, eval₂ (Int.castRingHom F) x P = aeval x P := fun P => by
      rw [aeval_def, algebraMap_int_eq]
    simp only [q, p, eval_mul, eval_C, eval_map, algebraMap_int_eq, e]
    simp_rw [mul_left_comm _ ((R : F)⁻¹), ← Finset.mul_sum, hi]
    field_simp
  have key := logHeight_eval_ge hq p h
  have hp : (fun k => (p k).eval x) = (R : F)⁻¹ • fun k => aeval x (f k) := by
    funext k
    simp [p, eval_map, aeval_def, algebraMap_int_eq]
  rw [hp, logHeight_smul_eq_logHeight _ (inv_ne_zero w221876)] at key
  have hB : mulHeightBound q ≤ ((2 : ℝ) ^ G g) ^ totalWeight F :=
    w269795 (fun b : ι × κ => a b.1 b.2) (G g) fun b => ((ha b.1).1 b.2).2.2
  have hd : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hκ : (Nat.card κ : ℝ) ≤ g := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (by omega : card κ ≤ g)
  have hN : ((g * 2 ^ G g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast w723943 hL g
  have w463900 : Real.log ((Nat.card κ : ℝ) ^ totalWeight F * max (mulHeightBound q) 1) ≤
      G' g * finrank ℚ F := by
    have hX : (Nat.card κ : ℝ) ^ totalWeight F * max (mulHeightBound q) 1 ≤
        ((g * 2 ^ G g : ℕ) : ℝ) ^ totalWeight F := by
      rw [Nat.cast_mul, mul_pow, Nat.cast_pow, Nat.cast_two]
      gcongr
      exact max_le hB (one_le_pow₀ (one_le_pow₀ one_le_two))
    rcases (show 0 ≤ (Nat.card κ : ℝ) ^ totalWeight F * max (mulHeightBound q) 1 by positivity).eq_or_lt
      with h0 | h0
    · rw [← h0, Real.log_zero]
      positivity
    · calc _ ≤ Real.log (((g * 2 ^ G g : ℕ) : ℝ) ^ totalWeight F) := Real.log_le_log h0 hX
        _ = totalWeight F * Real.log ((g * 2 ^ G g : ℕ) : ℝ) := Real.log_pow _ _
        _ ≤ finrank ℚ F * G' g := by
            rw [hd]
            gcongr
            exact (Real.log_le_self (by positivity)).trans hN
        _ = _ := mul_comm _ _
  linarith

end w439130.V.w618655.w798481

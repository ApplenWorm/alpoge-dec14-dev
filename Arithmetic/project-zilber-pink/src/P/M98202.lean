import Mathlib
import P.M28223
import P.M72940
import P.M38332
import P.M83831
import P.M15397
import P.M55562

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.w849443.w591507

open w211692 w211692.w849443

noncomputable section

theorem w235823 : w211692.w849443.w270066 := by
  intro k θ Q hQ
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f : ℕ → (Fin k → ℤ) := fun u j => ⌊Int.fract ((u : ℝ) * θ j) * (Q : ℝ)⌋
  let s : Finset ℕ := Finset.range (Q ^ k + 1)
  let t : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (Q : ℤ)
  have ht : t.card = Q ^ k := by simp [t, Fintype.card_piFinset, Int.card_Ico]
  have hmaps : ∀ u ∈ s, f u ∈ t := by
    intro u _
    simp only [t, f, Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) w332728.le), ?_⟩
    rw [Int.floor_lt]
    push_cast
    calc Int.fract ((u : ℝ) * θ j) * (Q : ℝ) < 1 * (Q : ℝ) :=
          mul_lt_mul_of_pos_right (Int.fract_lt_one _) w332728
      _ = (Q : ℝ) := one_mul _
  have hc : t.card < s.card := by rw [ht, Finset.card_range]; omega
  obtain ⟨u1, hu1, w780697, hu2, w713276, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have key : ∀ v w : ℕ, v ∈ s → w ∈ s → v < w → f v = f w →
      ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
        ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) := by
    intro v w w573381 hw hvw hf
    refine ⟨w - v, fun j => ⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋, by omega, ?_, ?_⟩
    · simp only [s, Finset.mem_range] at w573381 hw; omega
    · intro j
      have h1 : ⌊Int.fract ((v : ℝ) * θ j) * (Q : ℝ)⌋ = ⌊Int.fract ((w : ℝ) * θ j) * (Q : ℝ)⌋ :=
        congrFun hf j
      have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
      have h3 : |Int.fract ((v : ℝ) * θ j) * (Q : ℝ) - Int.fract ((w : ℝ) * θ j) * (Q : ℝ)| =
          |Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j)| * (Q : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos w332728, abs_sub_comm]
      have e : ((w - v : ℕ) : ℝ) * θ j - (((⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋ : ℤ)) : ℝ) =
          Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j) := by
        rw [Nat.cast_sub hvw.le]; push_cast; unfold Int.fract; ring
      rw [e, lt_div_iff₀ w332728]
      linarith
  rcases Nat.lt_or_gt_of_ne w713276 with h | h
  · exact key u1 w780697 hu1 hu2 h heq
  · exact key w780697 u1 hu2 hu1 h heq.symm

theorem w183341 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP : ∀ j, P (Sum.inr j) ≠ 0) (s t : ℤ)
    (a a' : Fin k → ℤ) :
    w721536 (fun l => s * a l + t * a' l) P = w721536 a P ^ s * w721536 a' P ^ t := by
  unfold w721536
  rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_add₀ (hP j), mul_comm s, mul_comm t, zpow_mul, zpow_mul]

theorem w654309 {k : ℕ} (a a' : Fin k → ℤ) (hind : LinearIndependent ℤ ![a, a']) :
    ∃ i i' : Fin k, w887763 a a' i i' ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have ha0 : a ≠ 0 := by simpa using hind.ne_zero 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
  have hrel : a' i • a + (-(a i)) • a' = 0 := by
    funext l
    have := hcon i l
    unfold w887763 at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -this
  have := (LinearIndependent.pair_iff.mp hind) (a' i) (-(a i)) hrel
  exact hi (by simpa using this.2)

theorem w266009 : w211692.w849443.w345781 := by
  intro n k P a a' hP hind ha ha'
  obtain ⟨i0, w695374, w802658⟩ := w654309 a a' hind
  obtain ⟨⟨j, j'⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k))
    (fun p => |w887763 a a' p.1 p.2|) ⟨(i0, w695374), Finset.mem_univ _⟩
  have w098429 : ∀ l l' : Fin k, |w887763 a a' l l'| ≤ |w887763 a a' j j'| :=
    fun l l' => hmax (l, l') (Finset.mem_univ _)
  have hM : w887763 a a' j j' ≠ 0 := by
    intro h0
    have := w098429 i0 w695374
    rw [h0, abs_zero] at this
    exact w802658 (abs_nonpos_iff.mp this)
  have w610183 : j ≠ j' := by
    rintro rfl
    apply hM
    unfold w887763; ring
  refine ⟨j, j', fun l => a' j' * a l + (-(a j')) * a' l, fun l => a j * a' l + (-(a' j)) * a l,
    w610183, hM, w098429, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold w887763; ring
  · ring
  · ring
  · unfold w887763; ring
  · intro l
    have e : a' j' * a l + (-(a j')) * a' l = w887763 a a' l j' := by unfold w887763; ring
    show |a' j' * a l + (-(a j')) * a' l| ≤ _
    rw [e]; exact w098429 l j'
  · intro l
    have e : a j * a' l + (-(a' j)) * a l = w887763 a a' j l := by unfold w887763; ring
    show |a j * a' l + (-(a' j)) * a l| ≤ _
    rw [e]; exact w098429 j l
  · rw [w183341 P hP, ha, ha', one_zpow, one_zpow, one_mul]
  · rw [w183341 P hP, ha, ha', one_zpow, one_zpow, one_mul]

theorem w297631 {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ w733392.v818239 t := by
  unfold w733392.v818239 NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) :=
      IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem w799838 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP0 : ∀ j, P (Sum.inr j) ≠ 0)
    (halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j))) (b e : Fin k → ℤ) (m : ℕ)
    (hm : w721536 b P ^ m = w721536 e P) :
    (m : ℝ) * w733392.v818239 (w721536 b P) ≤ ∑ j, |(e j : ℝ)| * w733392.v818239 (P (Sum.inr j)) := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun j => P (Sum.inr j))
  have hS : ∀ z ∈ Set.range (fun j => P (Sum.inr j)), IsIntegral ℚ z := by
    rintro _ ⟨j, rfl⟩; exact (halg j).isIntegral
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS
  haveI : NumberField K := {}
  let x : Fin k → K := fun j => ⟨P (Sum.inr j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have hx : ∀ j, algebraMap K ℂ (x j) = P (Sum.inr j) := fun j => rfl
  have w883883 : ∀ c : Fin k → ℤ, w721536 c P = algebraMap K ℂ (∏ j, x j ^ c j) := by
    intro c; unfold w721536; rw [map_prod]; simp only [map_zpow₀, hx]
  have w751357 : ∀ z : K, w733392.v818239 (algebraMap K ℂ z) = w733392.v818239 z :=
    fun z => w733392.G.w223337 K ℂ (algebraMap K ℂ) z
  have hb1 : ∀ z : K, Height.logHeight₁ z = (Module.finrank ℚ K : ℝ) * w733392.v818239 z :=
    w733392.G.w373690 K
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
  have w462571 : (∏ j, x j ^ b j) ^ m = ∏ j, x j ^ e j := by
    apply (algebraMap K ℂ).injective
    rw [map_pow, ← w883883, ← w883883, hm]
  have hL : (m : ℝ) * Height.logHeight₁ (∏ j, x j ^ b j) ≤
      ∑ j, |(e j : ℝ)| * Height.logHeight₁ (x j) := by
    rw [← Height.logHeight₁_pow, w462571]
    refine le_trans (Height.logHeight₁_prod_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Height.logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]
  rw [hb1] at hL
  simp only [hb1] at hL
  rw [w883883 b, w751357]
  have hxj : ∀ j, w733392.v818239 (P (Sum.inr j)) = w733392.v818239 (x j) := fun j => by rw [← hx j, w751357]
  simp only [hxj]
  have e1 : (m : ℝ) * ((Module.finrank ℚ K : ℝ) * w733392.v818239 (∏ j, x j ^ b j)) =
      (Module.finrank ℚ K : ℝ) * ((m : ℝ) * w733392.v818239 (∏ j, x j ^ b j)) := by ring
  have e2 : ∑ j, |(e j : ℝ)| * ((Module.finrank ℚ K : ℝ) * w733392.v818239 (x j)) =
      (Module.finrank ℚ K : ℝ) * ∑ j, |(e j : ℝ)| * w733392.v818239 (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1, e2] at hL
  exact le_of_mul_le_mul_left hL hD

theorem w401812 : w211692.w849443.w830651 := by
  intro w292185 n k P a H Q hP0 w409534 w550723 ha0 w350689 hQ
  classical
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have w146387 : 1 / (Q : ℝ) ≤ 1 := by rw [div_le_one w332728]; exact_mod_cast hQ
  obtain ⟨i0, w802658⟩ := Function.ne_iff.mp ha0
  have hA1 : 1 ≤ w675115 a := le_trans (Int.natAbs_pos.mpr w802658) (w643847 a i0)
  have w921895 : (0 : ℝ) < (w675115 a : ℝ) := by exact_mod_cast hA1
  have w461123 : ∀ j, |(a j : ℝ)| ≤ (w675115 a : ℝ) := by
    intro j
    have h := w643847 a j
    have h' : ((a j).natAbs : ℝ) ≤ (w675115 a : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  obtain ⟨w874362, -, hjm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨i0, Finset.mem_univ _⟩ (fun j => (a j).natAbs)
  obtain ⟨u, b, hu1, w565316, hb⟩ := w292185 k (fun j => (a j : ℝ) / (w675115 a : ℝ)) Q hQ
  have w826580 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hbz : ∀ j, a j = 0 → b j = 0 := by
    intro j hj
    have h := hb j
    simp only [hj, Int.cast_zero, zero_div, mul_zero, zero_sub, abs_neg] at h
    have h' : |(b j : ℝ)| < 1 := lt_of_lt_of_le h w146387
    have h'' : |b j| < 1 := by exact_mod_cast h'
    exact Int.abs_lt_one_iff.mp h''
  have w757184 : ∀ j, (a j).natAbs = w675115 a → b j ≠ 0 := by
    intro j hj w055743
    have h := hb j
    rw [w055743, Int.cast_zero, sub_zero, abs_mul, abs_div, abs_of_pos w921895] at h
    have h2 : |(a j : ℝ)| = (w675115 a : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, hj]
    rw [h2, div_self w921895.ne', mul_one, abs_of_pos (by linarith)] at h
    linarith
  refine ⟨b, ?_, ?_, hbz, w757184, ?_⟩
  · intro h0
    have hsup : w675115 a = (a w874362).natAbs := hjm
    exact w757184 w874362 hsup.symm (by rw [h0]; rfl)
  · intro j
    have h := hb j
    have hx : |(u : ℝ) * ((a j : ℝ) / (w675115 a : ℝ))| ≤ (u : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u), abs_div, abs_of_pos w921895]
      calc (u : ℝ) * (|(a j : ℝ)| / (w675115 a : ℝ)) ≤ (u : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one w921895]; exact w461123 j
        _ = u := mul_one _
    have hr : |(b j : ℝ)| < ((Q : ℝ) ^ k) + 1 := by
      have w600385 : (u : ℝ) ≤ (Q : ℝ) ^ k := by exact_mod_cast w565316
      have := abs_sub_abs_le_abs_sub ((u : ℝ) * ((a j : ℝ) / (w675115 a : ℝ))) (b j : ℝ)
      rw [abs_sub_comm] at this
      have h3 := abs_sub_abs_le_abs_sub (b j : ℝ) ((u : ℝ) * ((a j : ℝ) / (w675115 a : ℝ)))
      rw [abs_sub_comm] at h3
      linarith
    have hr' : |b j| < (Q : ℤ) ^ k + 1 := by exact_mod_cast hr
    exact Int.lt_add_one_iff.mp hr'
  · let e : Fin k → ℤ := fun l => (w675115 a : ℤ) * b l + (-(u : ℤ)) * a l
    have hm : w721536 b P ^ (w675115 a) = w721536 e P := by
      rw [w183341 P hP0, w350689, one_zpow, mul_one, zpow_natCast]
    have hle := w799838 P hP0 w409534 b e (w675115 a) hm
    have he : ∀ j, |(e j : ℝ)| ≤ (w675115 a : ℝ) / (Q : ℝ) := by
      intro j
      have h := hb j
      have e1 : (e j : ℝ) = -((w675115 a : ℝ) * ((u : ℝ) * ((a j : ℝ) / (w675115 a : ℝ)) - (b j : ℝ))) := by
        simp only [e]; push_cast; field_simp; ring
      rw [e1, abs_neg, abs_mul, abs_of_pos w921895]
      have : (w675115 a : ℝ) * |(u : ℝ) * ((a j : ℝ) / (w675115 a : ℝ)) - (b j : ℝ)| <
          (w675115 a : ℝ) * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left h w921895
      rw [mul_one_div] at this
      exact this.le
    have hsum : ∑ j, |(e j : ℝ)| * w733392.v818239 (P (Sum.inr j)) ≤
        ∑ _j : Fin k, (w675115 a : ℝ) / (Q : ℝ) * H := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (he j) (w550723 j) (w297631 _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ w332728]
    have w911673 : (w675115 a : ℝ) * (w733392.v818239 (w721536 b P) * (Q : ℝ)) ≤ (w675115 a : ℝ) * ((k : ℝ) * H) := by
      calc (w675115 a : ℝ) * (w733392.v818239 (w721536 b P) * (Q : ℝ))
          = ((w675115 a : ℝ) * w733392.v818239 (w721536 b P)) * (Q : ℝ) := by ring
        _ ≤ ((k : ℝ) * ((w675115 a : ℝ) / (Q : ℝ) * H)) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans hle hsum) w332728.le
        _ = (w675115 a : ℝ) * ((k : ℝ) * H) := by field_simp
    exact le_of_mul_le_mul_left w911673 w921895

theorem w948760 : w211692.w849443.w323795 := w401812 w235823

theorem w255765 (h1 : w211692.w849443.v804937) (h2 : w211692.w849443.v972529) : w211692.w849443.w649542 := by
  intro n k P a H Q d F w995398 w617340 w887421 hP0 w550723 ha0 w350689 hQ w146646
  classical
  have hint : ∀ z : ℂ, z ∈ F → IsIntegral ℚ z := fun z hz =>
    (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : F))).mp (IsIntegral.of_finite ℚ _)
  have halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => (hint _ (w887421 j)).isAlgebraic
  obtain ⟨b, w055743, w959584, hbz, w757184, w514821⟩ := w948760 n k P a H Q hP0 halg w550723 ha0 w350689 hQ
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have w912729 : w721536 b P ∈ F := by
    unfold w721536
    exact prod_mem fun j _ => zpow_mem (w887421 j) (b j)
  have hα0 : w721536 b P ≠ 0 := by
    unfold w721536
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hP0 j)
  have w795580 : (minpoly ℚ (w721536 b P)).natDegree ≤ d := by
    have e : minpoly ℚ (w721536 b P) = minpoly ℚ (⟨w721536 b P, w912729⟩ : F) :=
      minpoly.algebraMap_eq (algebraMap F ℂ).injective (⟨w721536 b P, w912729⟩ : F)
    rw [e]
    exact le_trans (minpoly.natDegree_le _) w617340
  have w717103 : 1 ≤ (minpoly ℚ (w721536 b P)).natDegree := minpoly.natDegree_pos (hint _ w912729)
  have w110546 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans w717103 w795580
  have w640354 : ∃ m : ℕ, 0 < m ∧ w721536 b P ^ m = 1 := by
    by_contra hcon
    push_neg at hcon
    have hL := h1 (w721536 b P) hα0 (hint _ w912729).isAlgebraic hcon
    have he1 : (1 : ℝ) ≤ ((minpoly ℚ (w721536 b P)).natDegree : ℝ) := by exact_mod_cast w717103
    have hed : ((minpoly ℚ (w721536 b P)).natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast w795580
    have hlt : (k : ℝ) * H / (Q : ℝ) < 1 / (50 * (d : ℝ) ^ 3) := by
      rw [div_lt_div_iff₀ w332728 (by positivity)]
      have : (k : ℝ) * H * (50 * (d : ℝ) ^ 3) = 50 * (k : ℝ) * H * (d : ℝ) ^ 3 := by ring
      linarith
    have hle : 1 / (50 * (d : ℝ) ^ 3) ≤ 1 / (50 * ((minpoly ℚ (w721536 b P)).natDegree : ℝ) ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    linarith
  obtain ⟨m, hm, w683209⟩ := w640354
  have hfin : IsOfFinOrder (w721536 b P) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, w683209⟩
  have ho : 0 < orderOf (w721536 b P) := hfin.orderOf_pos
  have w563586 : orderOf (w721536 b P) ≤ 2 * d ^ 2 := h2 (w721536 b P) m d hm w683209 w795580
  have w176519 : ((orderOf (w721536 b P) : ℕ) : ℤ) ≤ 2 * (d : ℤ) ^ 2 := by exact_mod_cast w563586
  refine ⟨fun j => (orderOf (w721536 b P) : ℤ) * b j, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply w055743
    funext j
    have hj := congrFun h0 j
    simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hj
    rcases hj with h' | h'
    · omega
    · exact h'
  · have e : w721536 (fun j => (orderOf (w721536 b P) : ℤ) * b j) P = w721536 b P ^ orderOf (w721536 b P) := by
      unfold w721536
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [e]
    exact pow_orderOf_eq_one _
  · intro j
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul w176519 (w959584 j) (abs_nonneg _) (by positivity)
  · intro j hj
    simp [hbz j hj]
  · intro j hj
    exact mul_ne_zero (by exact_mod_cast ho.ne') (w757184 j hj)

theorem w324754 {k : ℕ} (c : Fin k → ℤ) (j : Fin k) (h : ∀ l, |c l| ≤ |c j|) :
    (c j).natAbs = w675115 c := by
  apply le_antisymm (w643847 c j)
  unfold w675115
  apply Finset.sup_le
  intro l _
  have := h l
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem w534904 (h1 : w211692.w849443.v804937) (h2 : w211692.w849443.v972529) : w211692.w849443.w767820 := by
  intro n k P a a' H Q d F w995398 w617340 w887421 hP0 w550723 hind ha ha' hQ w146646
  obtain ⟨j, j', c, c', w610183, hM, -, hcj, w843462, w874143, w506629, w005232, w211202, hyc, w742176⟩ :=
    w266009 n k P a a' hP0 hind ha ha'
  have hc0 : c ≠ 0 := fun h0 => hM (by rw [← hcj, h0]; rfl)
  have w911698 : c' ≠ 0 := fun h0 => hM (by rw [← w506629, h0]; rfl)
  obtain ⟨e, -, w446436, w758808, w134867, w099803⟩ :=
    w255765 h1 h2 n k P c H Q d F w995398 w617340 w887421 hP0 w550723 hc0 hyc hQ w146646
  obtain ⟨e', -, w168191, w636199, w236709, w990471⟩ :=
    w255765 h1 h2 n k P c' H Q d F w995398 w617340 w887421 hP0 w550723 w911698 w742176 hQ w146646
  refine ⟨j, j', e, e', w610183, ?_, w134867 j' w843462, w236709 j w874143, ?_, w758808, w636199, w446436, w168191⟩
  · exact w099803 j (w324754 c j (by rw [hcj]; exact w005232))
  · exact w990471 j' (w324754 c' j' (by rw [w506629]; exact w211202))

end

end w211692.w849443.w591507

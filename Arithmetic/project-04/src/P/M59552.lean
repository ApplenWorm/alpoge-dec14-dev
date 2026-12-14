import Mathlib
import P.M99736
import P.M57132

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open NumberField Module

variable {L : Type} [Field L] [NumberField L]

namespace P

theorem w163734 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) :
    w202979 D w p u u' = w202979 D w p u' u := by
  unfold w202979; rw [w518222]

theorem w491741 (D : ℕ) (hD : 1 ≤ D) (w : FinitePlace L) (p : ℕ) (x : L) :
    w202979 D w p ![x, 1] ![x, 1] = 0 := by
  unfold w202979
  rw [w901199, sub_self, map_zero, zero_div, zero_pow (by omega), zero_div,
    max_eq_left zero_le_one, Real.log_one]

omit [NumberField L] in
theorem w420380 (x : L) : (![x, 1] : Fin 2 → L) ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1

theorem w639890 {a : ℝ} (ha : 0 < a) : max 1 a⁻¹ = max 1 a / a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right ((one_le_inv₀ ha).mpr h), max_eq_left h, one_div]
  · rw [max_eq_left (inv_le_one_of_one_le₀ h), max_eq_right h, div_self ha.ne']

theorem w803901 (w : FinitePlace L) {x x' : L} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    v157470 w ![x⁻¹, 1] ![x'⁻¹, 1] = v157470 w ![x, 1] ![x', 1] := by
  have ha : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hb : 0 < w x' := FinitePlace.pos_iff.mpr hx'
  have w960052 : 0 < max 1 (w x) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmb : 0 < max 1 (w x') := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsub : x⁻¹ - x'⁻¹ = (x' - x) / (x * x') := by field_simp
  rw [w901199, w901199, hsub, map_div₀, map_mul, ← neg_sub x x', map_neg_eq_map, map_inv₀, map_inv₀,
    w639890 ha, w639890 hb]
  field_simp

variable {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ}

theorem w039271 (Λ : w502244 s s' p₀) {w : FinitePlace L} (hw : w ∈ Λ.S) : 0 < Λ.v153197 w := by
  unfold w502244.v153197
  have hp0 : ((Λ.p w : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Λ.prime w hw).ne_zero
  have h1 := (FinitePlace.pos_iff (w := w)).mpr hp0
  have h2 := Real.log_neg h1 (Λ.small w hw)
  linarith

theorem w983696 (Λ : w502244 s s' p₀) {w : FinitePlace L} (hw : w ∈ Λ.S) (a : K)
    (ha : w (s' a) ≤ 1) : w (s a - s' a) < 1 := by
  by_cases h : w (s a) ≤ 1
  · rw [← neg_sub, map_neg_eq_map]; exact Λ.law w hw a h
  · exfalso
    push Not at h
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at h
    have h1 : w (s a⁻¹) < 1 := by rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have h2 := Λ.law w hw a⁻¹ h1.le
    have h3 : w (s' a⁻¹) < 1 := by
      have h4 := w.add_le (s a⁻¹) (s' a⁻¹ - s a⁻¹)
      have e : s a⁻¹ + (s' a⁻¹ - s a⁻¹) = s' a⁻¹ := by ring
      rw [e] at h4
      exact lt_of_le_of_lt h4 (max_lt h1 h2)
    rw [map_inv₀, map_inv₀] at h3
    have w782775 : 0 < w (s' a) := FinitePlace.pos_iff.mpr ((map_ne_zero s').mpr ha0)
    have h5 := (inv_lt_one₀ w782775).mp h3
    linarith

theorem w669782 [NumberField K] (f : K →+* L) :
    finrank ℚ f.toRatAlgHom.fieldRange = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq.symm

theorem w843662 [NumberField K] (Λ : w502244 s s' p₀) {D : ℕ} (hD : finrank ℚ K ^ 2 ≤ D)
    {w : FinitePlace L} (hw : w ∈ Λ.S) (t : K) :
    v157470 w ![s t, 1] ![s' t, 1] ^ D ≤ w ((Λ.p w : ℕ) : L) := by
  set E : IntermediateField ℚ L := s.toRatAlgHom.fieldRange ⊔ s'.toRatAlgHom.fieldRange with hE
  have hEfin : finrank ℚ E ≤ D := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [w669782, w669782, ← sq]
    exact hD
  have hmem : ∀ y : K, s' y - s y ∈ E := by
    intro y
    have h1 : s y ∈ E := (le_sup_left : s.toRatAlgHom.fieldRange ≤ E) ⟨y, rfl⟩
    have h2 : s' y ∈ E := (le_sup_right : s'.toRatAlgHom.fieldRange ≤ E) ⟨y, rfl⟩
    exact sub_mem h2 h1
  have key : ∀ y : K, w (s y) ≤ 1 → v157470 w ![s y, 1] ![s' y, 1] ^ D ≤ w ((Λ.p w : ℕ) : L) := by
    intro y hy
    have h1 := Λ.law w hw y hy
    have h2 : w (s' y) ≤ 1 := by
      have h3 := w.add_le (s y) (s' y - s y)
      have e : s y + (s' y - s y) = s' y := by ring
      rw [e] at h3
      exact h3.trans (max_le hy h1.le)
    rw [w901199, max_eq_left hy, max_eq_left h2, mul_one, div_one, ← neg_sub, map_neg_eq_map]
    exact w076968 w (Λ.prime w hw) (Λ.small w hw) E hEfin (hmem y) h1
  by_cases ht : w (s t) ≤ 1
  · exact key t ht
  · push Not at ht
    have w846707 : t ≠ 0 := by rintro rfl; norm_num at ht
    have h := key t⁻¹ (by rw [map_inv₀, map_inv₀]; exact (inv_lt_one_of_one_lt₀ ht).le)
    rwa [map_inv₀, map_inv₀, w803901 w ((map_ne_zero s).mpr w846707) ((map_ne_zero s').mpr w846707)] at h

end P

theorem w844380 {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ} (D : ℕ) (Λ : w502244 s s' p₀)
    (a b c : FinitePlace L → L) :
    (∀ w ∈ Λ.S, 0 < Λ.v153197 w) ∧ Λ.v851367 D a b = Λ.v851367 D b a ∧
      Λ.v851367 D a c ≤ Λ.v851367 D a b + Λ.v851367 D b c ∧ (1 ≤ D → Λ.v851367 D a a = 0) ∧
      ∑ w ∈ Λ.S.filter (fun w => ¬ v157470 w ![a w, 1] ![b w, 1] < 1), Λ.v153197 w ≤ Λ.v851367 D a b := by
  refine ⟨fun w hw => P.w039271 Λ hw, ?_, ?_, ?_, ?_⟩
  · unfold w502244.v851367; exact Finset.sum_congr rfl fun w _ => P.w163734 _ _ _ _ _
  · unfold w502244.v851367
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ => P.w335783 _ _ _ _ _ _ (P.w420380 _)
  · intro hD; unfold w502244.v851367; exact Finset.sum_eq_zero fun w _ => P.w491741 D hD w _ _
  · unfold w502244.v851367
    calc ∑ w ∈ Λ.S.filter (fun w => ¬ v157470 w ![a w, 1] ![b w, 1] < 1), Λ.v153197 w
        = ∑ w ∈ Λ.S.filter (fun w => ¬ v157470 w ![a w, 1] ![b w, 1] < 1),
            w202979 D w (Λ.p w) ![a w, 1] ![b w, 1] := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [Finset.mem_filter] at hw
          have h1 : v157470 w ![a w, 1] ![b w, 1] = 1 := le_antisymm (P.w073107 _ _ _) (not_lt.mp hw.2)
          unfold w502244.v153197
          rw [P.w372989 _ _ _ _ _ h1]
      _ ≤ ∑ w ∈ Λ.S, w202979 D w (Λ.p w) ![a w, 1] ![b w, 1] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun w _ _ => P.w270999 _ _ _ _ _

theorem w420963 {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ} (Λ : w502244 s s' p₀) :
    ∃ Λ' : w502244 s' s p₀, Λ'.wt = Λ.wt :=
  ⟨{ S := Λ.S, p := Λ.p, prime := Λ.prime, w641148 := Λ.w641148, small := Λ.small,
     law := fun _ hw a ha => P.w983696 Λ hw a ha }, rfl⟩

theorem w625609 {K : Type} [Field K] [NumberField K] (S : v232698 K L) (τ : w370243 K L) (x : K) :
    S.v641011 τ (S.v201174 x) = 0 := by
  unfold v232698.v641011 w502244.v851367
  refine Finset.sum_eq_zero fun w hw => ?_
  have hst : τ.u S.s (S.v201174 x).1 w = S.s ((x - τ.a w) / τ.c w) := by
    simp [w370243.u, v232698.v201174, map_div₀, map_sub]
  have w903689 : τ.u S.s' (S.v201174 x).2 w = S.s' ((x - τ.a w) / τ.c w) := by
    simp [w370243.u, v232698.v201174, map_div₀, map_sub]
  rw [hst, w903689]
  have h := P.w843662 S.Λ S.hD hw ((x - τ.a w) / τ.c w)
  have hp0 : 0 < w ((S.Λ.p w : ℕ) : L) :=
    FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (S.Λ.prime w hw).ne_zero)
  unfold w202979
  rw [max_eq_left ((div_le_one hp0).mpr h), Real.log_one]

end w018216

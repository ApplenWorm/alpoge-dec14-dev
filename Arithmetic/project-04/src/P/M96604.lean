module
public import P.M73884

@[expose] public section

noncomputable section
namespace w439130.V.v651840
open Polynomial

section Lemmas
variable {M : Type} [Field M] (O : ValuationSubring M)

theorem w550841 (B : Multiset M) (hB : ∀ b ∈ B, O.valuation b < 1) :
    (B.map fun b => 1 - C b * X).prod.coeff 0 = 1 ∧
      ∀ j, O.valuation ((B.map fun b => 1 - C b * X).prod.coeff (j + 1)) < 1 := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨by simp, fun j => by simp [coeff_one]⟩
  | cons b B ih =>
    have hb : O.valuation b < 1 := hB b (Multiset.mem_cons_self b B)
    obtain ⟨h0, hs⟩ := ih fun c hc => hB c (Multiset.mem_cons_of_mem hc)
    have hle : ∀ j, O.valuation ((B.map fun b => 1 - C b * X).prod.coeff j) ≤ 1 := by
      intro j
      cases j with
      | zero => rw [h0, map_one]
      | succ j => exact (hs j).le
    rw [Multiset.map_cons, Multiset.prod_cons]
    have e : (1 - C b * X) * (B.map fun b => 1 - C b * X).prod =
        (B.map fun b => 1 - C b * X).prod - C b * (X * (B.map fun b => 1 - C b * X).prod) := by ring
    rw [e]
    refine ⟨by simp [h0], fun j => ?_⟩
    rw [coeff_sub, coeff_C_mul, coeff_X_mul]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hs j) ?_)
    calc O.valuation (b * (B.map fun b => 1 - C b * X).prod.coeff j)
        = O.valuation b * O.valuation ((B.map fun b => 1 - C b * X).prod.coeff j) := map_mul _ _ _
      _ ≤ O.valuation b := mul_le_of_le_one_right' (hle j)
      _ < 1 := hb

theorem w696538 [IsAlgClosed M] (h : M[X]) (hle : ∀ j, O.valuation (h.coeff j) ≤ 1)
    (h0 : h.coeff 0 = 1) {j : ℕ} (hj : O.valuation (h.coeff (j + 1)) = 1) :
    ∃ r, h.IsRoot r ∧ O.valuation r = 1 := by
  by_contra w713276
  push Not at w713276
  have w183632 : h ≠ 0 := by
    rintro rfl
    simp at h0
  have w619423 : ∀ r ∈ h.roots, 1 < O.valuation r := by
    intro r hr
    have w432456 : h.IsRoot r := (mem_roots w183632).1 hr
    refine lt_of_le_of_ne ?_ (w713276 r w432456).symm
    by_contra hlt
    push Not at hlt
    have hS : O.valuation (∑ i ∈ Finset.range h.natDegree, h.coeff (i + 1) * r ^ (i + 1)) < 1 := by
      refine (O.valuation).map_sum_lt one_ne_zero fun i _ => ?_
      rw [map_mul, map_pow]
      calc O.valuation (h.coeff (i + 1)) * O.valuation r ^ (i + 1) ≤ O.valuation r ^ (i + 1) :=
            mul_le_of_le_one_left' (hle _)
        _ < 1 := pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero i)
    have w000881 : h.eval r = (∑ i ∈ Finset.range h.natDegree, h.coeff (i + 1) * r ^ (i + 1)) + 1 := by
      rw [eval_eq_sum_range, Finset.sum_range_succ', h0, pow_zero, mul_one]
    have w573381 : O.valuation (h.eval r) = 1 := by
      rw [w000881, (O.valuation).map_add_eq_of_lt_right (by rwa [map_one]), map_one]
    rw [w432456.eq_zero, map_zero] at w573381
    exact zero_ne_one w573381
  have w313138 : ∀ a ∈ h.roots, X - C a = C (-a) * (1 - C a⁻¹ * X) := by
    intro a ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      simpa using w619423 0 ha
    have e : C a * C a⁻¹ = (1 : M[X]) := by rw [← C_mul, mul_inv_cancel₀ ha0, C_1]
    rw [C_neg]
    linear_combination (-X) * e
  have hA : (h.roots.map fun a => C (-a)).prod = C (h.roots.map fun a => -a).prod := by
    rw [map_multiset_prod C, Multiset.map_map]
    rfl
  have hQ : (h.roots.map fun a => 1 - C a⁻¹ * X) = ((h.roots.map (·⁻¹)).map fun b => 1 - C b * X) := by
    rw [Multiset.map_map]
    rfl
  have w682728 : h = C (h.leadingCoeff * (h.roots.map fun a => -a).prod) *
      ((h.roots.map (·⁻¹)).map fun b => 1 - C b * X).prod := by
    calc h = C h.leadingCoeff * (h.roots.map fun a => X - C a).prod :=
          (C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree).symm
      _ = _ := by rw [Multiset.map_congr rfl w313138, Multiset.prod_map_mul, hA, hQ, C_mul, mul_assoc]
  have hB : ∀ b ∈ h.roots.map (·⁻¹), O.valuation b < 1 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (w619423 a ha)
  obtain ⟨w307765, hQs⟩ := w550841 O _ hB
  have hc : h.leadingCoeff * (h.roots.map fun a => -a).prod = 1 := by
    have e := congrArg (coeff · 0) w682728
    simp only [coeff_C_mul] at e
    rw [h0, w307765, mul_one] at e
    exact e.symm
  have e := congrArg (coeff · (j + 1)) w682728
  simp only [coeff_C_mul, hc, one_mul] at e
  rw [e] at hj
  exact (hQs j).ne hj

theorem w845923 {k : Type} [Field k] (s : Multiset k) (hs : (1 : k) ∈ s) :
    2 ≤ (X * (s.map fun c => 1 + C c * X).prod).natDegree := by
  classical
  have w713276 : ∀ c : k, (1 + C c * X : k[X]) ≠ 0 := fun c h => by
    have e := congrArg (coeff · 0) h
    simp at e
  rw [← Multiset.cons_erase hs, Multiset.map_cons, Multiset.prod_cons]
  have hP : ((s.erase 1).map fun c => 1 + C c * X).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨c, _, hc⟩ := Multiset.mem_map.1 h
    exact w713276 c hc
  have h1 : 1 ≤ (1 + C (1 : k) * X).natDegree := le_natDegree_of_ne_zero (by simp [coeff_one])
  rw [natDegree_mul X_ne_zero (mul_ne_zero (w713276 1) hP), natDegree_mul (w713276 1) hP, natDegree_X]
  omega

end Lemmas

theorem w865944 : w878579 := by
  intro M _ _ _ O hQ x y₀ R hy₀ w713276 w752278
  classical
  obtain ⟨d, hd⟩ : ∃ d, d = x - y₀ := ⟨_, rfl⟩
  have w579870 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 w713276.symm
  have hxy : ∀ y ∈ R, x - y ≠ 0 := by
    intro y hy h
    have e := w752278 y hy
    rw [h, map_zero, ← hd] at e
    exact w579870 ((Valuation.zero_iff _).1 (le_antisymm e zero_le))
  have he : ∀ y ∈ R, d / (x - y) ∈ O := by
    intro y hy
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀]
    · rw [hd]; exact w752278 y hy
    · exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hxy y hy))
  let e : M → O := fun y => if hy : d / (x - y) ∈ O then ⟨d / (x - y), hy⟩ else 0
  have w681963 : ∀ y ∈ R, ((e y : O) : M) = d / (x - y) := by
    intro y hy
    simp [e, he y hy]
  let G : O[X] := X * (R.map fun y => 1 + C (e y) * X).prod
  have hG : G.map O.subtype = X * (R.map fun y => 1 + C (d / (x - y)) * X).prod := by
    simp only [G, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun y hy => ?_
    simp [ValuationSubring.subtype_apply, w681963 y hy]
  have hcomp : ((X - C x) * (R.map fun y => X - C y).prod).comp (C x + C d * X) =
      C (d * (R.map fun y => x - y).prod) * G.map O.subtype := by
    rw [hG, mul_comp, multiset_prod_comp, Multiset.map_map]
    have h1 : (X - C x).comp (C x + C d * X) = C d * X := by simp
    have h2 : ∀ y ∈ R, ((fun p => p.comp (C x + C d * X)) ∘ fun y => X - C y) y =
        C (x - y) * (1 + C (d / (x - y)) * X) := by
      intro y hy
      have e1 : C (x - y) * C (d / (x - y)) = C d := by
        rw [← C_mul]
        congr 1
        field_simp [hxy y hy]
      simp only [Function.comp_apply, sub_comp, X_comp, C_comp]
      rw [mul_add, mul_one, ← mul_assoc, e1, C_sub]
      ring
    have hA : (R.map fun y => C (x - y)).prod = C (R.map fun y => x - y).prod := by
      rw [map_multiset_prod C, Multiset.map_map]
      rfl
    rw [Multiset.map_congr rfl h2, Multiset.prod_map_mul, h1, hA, C_mul]
    ring
  have w083233 : ∀ n : ℕ, n ≠ 0 → ((n : ℕ) : IsLocalRing.ResidueField O) ≠ 0 := by
    intro n hn
    have hn' : (n : M) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hinv : (n : M)⁻¹ ∈ O := by simpa using hQ ((n : ℚ)⁻¹)
    rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_ne_zero_iff_isUnit]
    exact isUnit_iff_exists_inv.2 ⟨⟨(n : M)⁻¹, hinv⟩, Subtype.ext (by simp [hn'])⟩
  have he0 : e y₀ = 1 := Subtype.ext (by rw [w681963 y₀ hy₀, ← hd, div_self w579870]; rfl)
  have w654377 : G.map (IsLocalRing.residue O) =
      X * ((R.map e).map fun c => 1 + C (IsLocalRing.residue O c) * X).prod := by
    simp only [G, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_multiset_prod, Multiset.map_map,
      Function.comp_def, Polynomial.map_add, Polynomial.map_one, Polynomial.map_C]
  have hn2 : 2 ≤ (G.map (IsLocalRing.residue O)).natDegree := by
    have hm : (R.map e).map (fun c => 1 + C (IsLocalRing.residue O c) * X) =
        ((R.map e).map (IsLocalRing.residue O)).map fun c => 1 + C c * X := by
      simp only [Multiset.map_map]
      try rfl
    rw [w654377, hm]
    refine w845923 _ (Multiset.mem_map.2 ⟨1, Multiset.mem_map.2 ⟨y₀, hy₀, he0⟩, map_one _⟩)
  obtain ⟨j, hj⟩ : ∃ j, (G.map (IsLocalRing.residue O)).natDegree = j + 2 := ⟨_, (Nat.sub_add_cancel hn2).symm⟩
  have w679877 : G.map (IsLocalRing.residue O) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hn2
    omega
  have hlead : (G.map (IsLocalRing.residue O)).coeff (j + 1 + 1) ≠ 0 := by
    rw [show j + 1 + 1 = (G.map (IsLocalRing.residue O)).natDegree by omega]
    exact leadingCoeff_ne_zero.2 w679877
  have hunit : O.valuation (((derivative G).coeff (j + 1) : O) : M) = 1 := by
    rw [← O.valuation_eq_one_iff, ← IsLocalRing.residue_ne_zero_iff_isUnit, ← coeff_map, ← derivative_map,
      coeff_derivative]
    exact mul_ne_zero hlead (by rw [← Nat.cast_succ]; exact w083233 _ (Nat.succ_ne_zero _))
  have hcoeff : ∀ i, (derivative (G.map O.subtype)).coeff i = (((derivative G).coeff i : O) : M) := by
    intro i
    rw [derivative_map, coeff_map, ValuationSubring.subtype_apply]
  have h0 : (derivative (G.map O.subtype)).coeff 0 = 1 := by
    rw [coeff_derivative, hG, coeff_X_mul, coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
    simp
  obtain ⟨t, ht, htv⟩ := w696538 O (derivative (G.map O.subtype))
    (fun i => by rw [hcoeff]; exact O.valuation_le_one _) h0 (j := j) (by rw [hcoeff]; exact hunit)
  have w197245 := congrArg derivative hcomp
  have hq : derivative (C x + C d * X) = C d := by simp
  rw [derivative_comp, hq, derivative_C_mul] at w197245
  have h2 := congrArg (eval t) w197245
  have w423175 : eval t (C x + C d * X) = x + d * t := by simp
  rw [eval_mul, eval_mul, eval_C, eval_C, eval_comp, w423175, ht.eq_zero, mul_zero] at h2
  refine ⟨x + d * t, (mul_eq_zero.1 h2).resolve_left w579870, ?_⟩
  rw [show x - (x + d * t) = -(d * t) by ring, Valuation.map_neg, map_mul, htv, mul_one, hd]

end w439130.V.v651840

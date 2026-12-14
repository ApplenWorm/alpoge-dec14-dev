module
public import P.M62219
public import P.M53249

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

variable {sp : v921748 k L → v921748 w091031 w084172}

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] in
private theorem w698942 {ι : Type} (s : Finset ι) (x : ι → ℤ) :
    ∏ i ∈ s, WithZero.exp (x i) = WithZero.exp (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, WithZero.exp_add]

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] in
private theorem w477905 {P : v921748 k L} {a : L} (ha : P.1 a < 1) (n : ℕ) :
    P.1 (a ^ n) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, show -(n : ℤ) = n • (-1 : ℤ) by simp, WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le (w094055.v277543.1 ha) n

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] in
private theorem w082706 (D : w385141 k L) (Q : v921748 w091031 w084172) [DecidableEq (v921748 w091031 w084172)] :
    D.mapDomain sp Q = ∑ P ∈ D.support, if sp P = Q then D P else 0 := by
  simp [Finsupp.mapDomain, Finsupp.single_apply, Finsupp.sum]

theorem w656797 (hg : w236986 k L = w236986 w091031 w084172) (w217862 : ∀ Q : v921748 w091031 w084172, ∃ t : L,
      R.w595652 t ∧ Q.1 (R.v711957 t) ≤ 1 ∧ ∀ P, R.w623087 t P Q → sp P = Q)
    {D : w385141 k L} (hD : 0 ≤ D) {f : L} (hf : f ∈ w169090 D) : R.v711957 f ∈ w169090 (D.mapDomain sp) := by
  classical
  by_cases w784762 : f ∈ R.W
  swap
  · rw [w162003 w784762]
    exact zero_mem _
  refine w459524.2 fun Q => ?_
  obtain ⟨t, ht, hQ, w752278⟩ := w217862 Q
  set S := D.support.filter fun P => P.1 t ≤ 1 with hS
  have hloc : ∀ P ∈ S, ∃ a ∈ w557198 k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.v711957 a ≠ 0 ∧
      Q.v121985 (R.v711957 a) = if R.w623087 t P Q then 1 else 0 := fun P hP =>
    ht.w569756 hg (Finset.mem_filter.1 hP).2 hQ
  choose! a w772803 w437021 w745873 ha0 w468052 using hloc
  have w083233 : ∀ P, ((D P).toNat : ℤ) = D P := fun P => Int.toNat_of_nonneg (hD P)
  have hgA : f * ∏ P ∈ S, a P ^ (D P).toNat ∈ w557198 k t := by
    refine w516121.2 fun P' hP' => ?_
    rw [map_mul, map_prod]
    by_cases w037093 : P' ∈ S
    · rw [← Finset.mul_prod_erase S _ w037093]
      have h2 : P'.1 (a P' ^ (D P').toNat) ≤ WithZero.exp (-(D P')) := by
        simpa [w083233] using w477905 (w745873 P' w037093) (D P').toNat
      have h3 : ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat) ≤ 1 := Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (w516121.1 (w772803 P (Finset.mem_of_mem_erase hP)) P' hP') _
      calc P'.1 f * (P'.1 (a P' ^ (D P').toNat) * ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat))
          ≤ WithZero.exp (D P') * (WithZero.exp (-(D P')) * 1) :=
            mul_le_mul' (w459524.1 hf P') (mul_le_mul' h2 h3)
        _ = 1 := by rw [mul_one, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    · have w758293 : D P' = 0 := by
        by_contra h
        exact w037093 (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hP'⟩)
      have h1 : P'.1 f ≤ 1 := by simpa [w758293] using w459524.1 hf P'
      exact mul_le_one' h1 (Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (w516121.1 (w772803 P hP) P' hP') _)
  have hpW : ∀ P ∈ S, a P ^ (D P).toNat ∈ R.W := fun P hP => pow_mem (w437021 P hP) _
  have w850544 := w516121.1 (ht.w963770 hgA) Q hQ
  rw [w307955 w784762 (prod_mem hpW), w008382 hpW, map_mul, map_prod] at w850544
  let c : v921748 k L → ℤ := fun P => if R.w623087 t P Q then D P else 0
  have hfac : ∀ P ∈ S, Q.1 (R.v711957 (a P ^ (D P).toNat)) = WithZero.exp (-c P) := by
    intro P hP
    rw [w953031, map_pow, Q.w719894 (ha0 P hP), w468052 P hP, ← WithZero.exp_nsmul]
    congr 1
    by_cases hN : R.w623087 t P Q
    · simp [c, hN, w083233]
    · simp [c, hN]
  rw [Finset.prod_congr rfl hfac, w698942, Finset.sum_neg_distrib] at w850544
  have hc : ∑ P ∈ S, c P ≤ D.mapDomain sp Q := by
    rw [w082706]
    calc ∑ P ∈ S, c P ≤ ∑ P ∈ S, if sp P = Q then D P else 0 := Finset.sum_le_sum fun P _ => by
          by_cases hN : R.w623087 t P Q
          · simp [c, hN, w752278 P hN]
          · simp only [c, hN, ite_false]
            split_ifs
            · exact hD P
            · exact le_rfl
      _ ≤ ∑ P ∈ D.support, if sp P = Q then D P else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => by
            split_ifs
            · exact hD P
            · exact le_rfl
  calc Q.1 (R.v711957 f)
      = Q.1 (R.v711957 f) * WithZero.exp (-∑ P ∈ S, c P) * WithZero.exp (∑ P ∈ S, c P) := by
        rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
    _ ≤ 1 * WithZero.exp (∑ P ∈ S, c P) := mul_le_mul' w850544 le_rfl
    _ ≤ WithZero.exp (D.mapDomain sp Q) := by rw [one_mul]; exact WithZero.exp_le_exp.2 hc

theorem v407544.w230555 (h : R.v407544)
    (w217862 : ∀ D : w385141 k L, 0 ≤ D → ∀ f ∈ w169090 D, R.v711957 f ∈ w169090 (D.mapDomain sp)) : R.w300617 sp := by
  intro D f hf
  by_cases w784762 : f ∈ R.W
  swap
  · rw [w162003 w784762]
    exact zero_mem _
  obtain ⟨t, ht⟩ := h.w500693
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (v921748 k L))
  set E : w385141 k L := D⁻ + (2 * w236986 k L) • v749107 P₀ with hE
  have w167635 : 0 ≤ (2 * w236986 k L) • v749107 P₀ := nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) _
  have w076856 : 0 ≤ E := add_nonneg (negPart_nonneg D) w167635
  have w744559 : 2 * (w236986 k L : ℤ) ≤ E.degree := by
    have := w094055.w073840 (negPart_nonneg D)
    rw [hE, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one]
    push_cast
    omega
  have hDE : 0 ≤ D + E := by
    rw [hE, ← add_assoc]
    refine add_nonneg ?_ w167635
    have := neg_le_negPart D
    rwa [neg_le_iff_add_nonneg, add_comm] at this
  have w569723 : (E.mapDomain sp).degree = E.degree := v358790 sp E
  have hres : R.w389292 (w169090 E) = w169090 (E.mapDomain sp) := by
    refine ht.w265268 (w217862 E w076856) ?_
    have h1 := w691504 (k := k) (L := L) (D := E) (by omega)
    have h2 := w691504 (k := w091031) (L := w084172) (D := E.mapDomain sp) (by rw [w569723, ← h.w858492]; omega)
    rw [← h.w858492, w569723] at h2
    unfold v750528 at h1 h2
    omega
  refine w459524.2 fun Q => ?_
  obtain ⟨ub, w108786, w216412, w216601⟩ := w370199 (k := w091031) (L := w084172) (D := E.mapDomain sp)
    (by rw [w569723, ← h.w858492]; exact w744559) {Q}
  obtain ⟨u, w281942, w738766, rfl⟩ := w905055.1 (hres ▸ w108786)
  have hfu := w217862 (D + E) hDE (f * u) (w491780 hf w281942)
  rw [w307955 w784762 w738766, Finsupp.mapDomain_add] at hfu
  have hQ := w459524.1 hfu Q
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add, Q.w719894 w216412, w216601 Q (Finset.mem_singleton_self Q),
    neg_neg] at hQ
  exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 WithZero.exp_ne_zero)).1 hQ

theorem v407544.w084390 (h : R.v407544) : ∃ sp, R.w300617 sp := by
  obtain ⟨sp, w217862⟩ := h.w223917
  exact ⟨sp, h.w230555 fun _ hD _ hf => w656797 h.w858492 w217862 hD hf⟩

end v760493

end w439130.w250134

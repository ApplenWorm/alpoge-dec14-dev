import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

private noncomputable def w418499 (b : Valuation Ω ℝ≥0) (l : L) (p : Polynomial Ω) : ℤ :=
  ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ)

private theorem w149286 (l : L) {p : Polynomial Ω} (hp : p ≠ 0) :
    {c | b (c - algebraMap L Ω l) < 1 ∧ (p.rootMultiplicity c : ℤ) ≠ 0}.Finite := by
  refine (p.roots.toFinset.finite_toSet).subset fun c hc => ?_
  have h0 : 0 < p.rootMultiplicity c := by
    have := hc.2
    omega
  simpa [Multiset.mem_toFinset, mem_roots hp] using (rootMultiplicity_pos hp).1 h0

private theorem w803645 (l : L) {p q : Polynomial Ω} (hp : p ≠ 0) (hq : q ≠ 0) :
    w418499 b l (p * q) = w418499 b l p + w418499 b l q := by
  unfold w418499
  rw [← w136495 _ (w149286 l hp) (w149286 l hq)]
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  rw [rootMultiplicity_mul (mul_ne_zero hp hq)]
  push_cast
  rfl

private theorem w239733 (l : L) (a : Ω) : w418499 b l (C a) = 0 := by
  simp [w418499, rootMultiplicity_C]

private theorem w625150 (l : L) (c : Ω) :
    w418499 b l (X - C c) = if b (c - algebraMap L Ω l) < 1 then 1 else 0 := by
  unfold w418499
  rw [w171112 _ _ {c} fun x _ hx => by
    rw [rootMultiplicity_X_sub_C] at hx
    by_contra h
    simp_all]
  by_cases h : b (c - algebraMap L Ω l) < 1 <;> simp [h, rootMultiplicity_X_sub_C]

private theorem w788288 {a : Ω} {a' : L} (h : b (a - algebraMap L Ω a') < 1) :
    w781595 b (C a) (C a') := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h
  · simp [coeff_C, hk.ne']

private theorem w308389 {c : Ω} {c' : L} (h : b (c - algebraMap L Ω c') < 1) :
    w781595 b (X - C c) (X - C c') := by
  intro k
  rcases k with _ | _ | k
  · rw [← b.map_neg]
    convert h using 2
    simp [coeff_X_zero]
    ring
  · simp [coeff_X]
  · simp [coeff_X]

private theorem w888344 {d : Ω} (h : b d < 1) : w781595 b (1 - C d * X) (1 : Polynomial L) := by
  intro k
  simp only [coeff_sub, coeff_one, coeff_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · simpa using h
  · simp

private theorem w561464 (hK : w184750 L b) {p u q : Polynomial Ω} {p' u' : Polynomial L} (hpu : p = u * q)
    (hp : w781595 b p p') (hp0 : p' ≠ 0) (hu : w781595 b u u') (hu0 : u' ≠ 0) :
    ∃ q' : Polynomial L, w781595 b q q' ∧ p' = u' * q' ∧ q' ≠ 0 := by
  have h1 : w902116 b u = 1 := le_antisymm (hK.size u u' hu).1 (not_lt.1 fun h => hu0 ((hK.size u u' hu).2.2 h))
  have h2 : w902116 b q ≤ 1 := by
    have := (hK.size p p' hp).1
    rwa [hpu, hK.mul, h1, one_mul] at this
  obtain ⟨q', hq⟩ := hK.red q h2
  have h3 : p' = u' * q' := hK.uniq p _ _ hp (hpu ▸ hK.w574632 u q u' q' hu hq)
  exact ⟨q', hq, h3, fun h => hp0 (by simp [h3, h])⟩

private theorem w249799 (hK : w184750 L b) {p : Polynomial Ω} {p' : Polynomial L} (hp : w781595 b p p')
    (hp0 : p' ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hp0 ((hK.size 0 p' hp).2.2 (by simp [(hK.zero 0).2]))

private theorem w163760 (hb : w338792 L b) (hK : w184750 L b) (l : L) {p : Polynomial Ω} {p' : Polynomial L}
    (hd : p.natDegree = 0) (hp : w781595 b p p') :
    w418499 b l p = p'.rootMultiplicity l := by
  have hle : b (p.coeff 0) ≤ 1 := by
    have := (hK.size p p' hp).1
    exact (hK.coeff p 0).trans this
  obtain ⟨a', ha'⟩ := hb.residue _ hle
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
  have : p' = C a' := hK.uniq p _ _ hp (hC ▸ w788288 ha')
  rw [hC, w239733, this, rootMultiplicity_C]
  rfl

private theorem w226219 (hb : w338792 L b) (hK : w184750 L b) (l : L) (n : ℕ) :
    ∀ (p : Polynomial Ω) (p' : Polynomial L), p.natDegree = n → w781595 b p p' → p' ≠ 0 →
      w418499 b l p = p'.rootMultiplicity l := by
  have := hb.closed
  induction n with
  | zero => exact fun p p' hd hp hp0 => w163760 hb hK l hd hp
  | succ n ih =>
    intro p p' hd hp hp0
    have hpne := w249799 hK hp hp0
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hpne, hd]; exact_mod_cast Nat.succ_ne_zero n)
    set q := p /ₘ (X - C c) with w072005
    have hpq : p = (X - C c) * q := ((mul_divByMonic_eq_iff_isRoot).2 hc).symm
    have w146431 : q.natDegree = n := by
      rw [w072005, natDegree_divByMonic _ (monic_X_sub_C c), hd, natDegree_X_sub_C]; rfl
    have w076740 : q ≠ 0 := fun h => hpne (by rw [hpq, h, mul_zero])
    have w491568 : (X - C c : Polynomial Ω) ≠ 0 := X_sub_C_ne_zero c
    by_cases hcb : b c ≤ 1
    · obtain ⟨c', hc'⟩ := hb.residue c hcb
      have w008876 : (X - C c' : Polynomial L) ≠ 0 := X_sub_C_ne_zero c'
      obtain ⟨q', hq, hpq', w190203⟩ := w561464 hK hpq hp hp0 (w308389 hc') w008876
      rw [hpq, w803645 l w491568 w076740, w625150, ih q q' w146431 hq w190203, hpq',
        rootMultiplicity_mul (mul_ne_zero w008876 w190203), rootMultiplicity_X_sub_C]
      have key : b (c - algebraMap L Ω l) < 1 ↔ l = c' :=
        ⟨fun h => hb.w517104 h hc', fun h => h ▸ hc'⟩
      by_cases hl : l = c'
      · subst hl
        simp [hc']
      · simp [hl, key]
    · have hc0 : c ≠ 0 := by rintro rfl; simp at hcb
      have w110546 : b c⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (not_le.1 hcb)
      set u : Polynomial Ω := 1 - C c⁻¹ * X
      set q₂ : Polynomial Ω := C (-c) * q
      have w745081 : X - C c = C (-c) * u := by
        simp only [u, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hc0, C_neg, C_1]
        ring
      have hpu : p = u * q₂ := by rw [hpq, w745081]; simp only [q₂]; ring
      have w235109 : u ≠ 0 := fun h => w491568 (by rw [w745081, h, mul_zero])
      have w348889 : q₂ ≠ 0 := mul_ne_zero (by simpa using hc0) w076740
      have w977204 : q₂.natDegree = n := by rw [natDegree_C_mul (neg_ne_zero.2 hc0), w146431]
      obtain ⟨q', hq, hpq', w190203⟩ := w561464 hK hpu hp hp0 (w888344 w110546) one_ne_zero
      have w965006 : ¬b (c - algebraMap L Ω l) < 1 := fun h => hcb (hb.w105734 h)
      have hu : w418499 b     l u = 0 := by
        have h1 : w418499     b l (X - C c) = w418499 b l (C (-c)) + w418499 b l u := by
          rw [w745081, w803645 l (by simpa using hc0) w235109]
        have h2 : (if b (c - algebraMap L Ω l) < 1 then (1 : ℤ) else 0) = 0 := by simp [w965006]
        rw [w625150, h2,      w239733, zero_add] at h1
        exact h1.symm
      rw [hpu, w803645        l w235109 w348889, hu, zero_add, ih q₂ q' w977204 hq w190203, hpq', one_mul]

theorem w198600 : w484837 := by
  intro hPL L Ω _ _ _ b hb p p' l hp hp0
  exact w226219 hb (hPL L Ω b hb) l _ p p' rfl hp hp0

end w439130.w902588.w984841

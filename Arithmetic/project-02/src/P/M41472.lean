module
public import P.M09964

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L]

theorem w691504 {D : w385141 k L} (hD : 2 * (w236986 k L : ℤ) - 1 ≤ D.degree) :
    (v750528 D : ℤ) + w236986 k L = D.degree + 1 := by
  obtain ⟨_, W, hW⟩ := w613443 (k := k) (F := L)
  have hc := hW.v599583
  have w285079 : v750528 (W - D) = 0 := by
    rw [v750528, w947708 (by rw [map_sub, hc.v957260.1]; omega), finrank_bot]
  have := hc D
  omega

omit [IsAlgClosed k] [w523590 k L] in
theorem w279540.v915263 {A : w385141 k L} {s : L} {P : v921748 k L} (h : w279540 A s P) : s ≠ 0 := by
  rintro rfl
  unfold w279540 at h
  exact WithZero.exp_ne_zero (h.symm.trans (map_zero _))

omit [IsAlgClosed k] [w523590 k L] in
theorem w788324 {A : w385141 k L} {s : L} (hs : s ≠ 0) {P : v921748 k L} :
    w279540 A s P ↔ P.v121985 s = -A P := by
  rw [w279540, P.w719894 hs, WithZero.exp_inj, neg_eq_iff_eq_neg]

omit [IsAlgClosed k] [w523590 k L] in
theorem w353837 {A : w385141 k L} {s : L} (hs : s ∈ w169090 A) {P : v921748 k L} :
    w279540 A s P ↔ s ∉ w169090 (A - v749107 P) :=
  ⟨w322116, w893083 hs⟩

omit [IsAlgClosed k] [w523590 k L] in
theorem w279540.mul {A B : w385141 k L} {s t : L} {P : v921748 k L} (h : w279540 A s P) (h' : w279540 B t P) :
    w279540 (A + B) (s * t) P := by
  unfold w279540 at *
  rw [map_mul, h, h', Finsupp.add_apply, WithZero.exp_add]

omit [IsAlgClosed k] [w523590 k L] in
theorem w279540.pow {A : w385141 k L} {s : L} {P : v921748 k L} (h : w279540 A s P) (m : ℕ) :
    w279540 ((m : ℤ) • A) (s ^ m) P := by
  unfold w279540 at *
  rw [map_pow, h, Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem w869521 {A : w385141 k L} {s : L} (hs : s ∈ w169090 A) (h0 : s ≠ 0) :
    ∃ Z : Finset (v921748 k L), (Z.card : ℤ) ≤ A.degree ∧ ∀ P, P ∈ Z ↔ ¬w279540 A s P := by
  have hE := Finsupp.le_def.1 ((w756711 h0).1 hs)
  refine ⟨(w269440 k s + A).support, ?_, fun P => ?_⟩
  · rw [← zero_add A.degree, ← w559978 (k := k) s, ← map_add, Finsupp.degree_apply,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := hE P
    have := Finsupp.mem_support_iff.1 hP
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  · rw [Finsupp.mem_support_iff, w788324 h0, Finsupp.add_apply, w042603]
    exact not_congr ⟨fun h => by omega, fun h => by omega⟩

theorem w841424 {D D₁ D₂ : w385141 k L} {s s' : L} (hs : s ∈ w169090 D₁) (hs' : s' ∈ w169090 D₂)
    (h0 : s ≠ 0) (w918091 : s' ≠ 0) (w559697 : ∀ P, w279540 D₁ s P ∨ w279540 D₂ s' P)
    (hD : 2 * (w236986 k L : ℤ) - 1 ≤ (D - D₁ - D₂).degree) :
    w169090 D = (w169090 (D - D₁)).map (LinearMap.mulLeft k s) ⊔ (w169090 (D - D₂)).map (LinearMap.mulLeft k s') := by
  have w795580 {E : w385141 k L} {t : L} (ht : t ∈ w169090 E) (w846707 : t ≠ 0) : 0 ≤ E.degree :=
    not_lt.1 fun h => w846707 (by simpa [w947708 h] using ht)
  have hle {E : w385141 k L} {t : L} (ht : t ∈ w169090 E) : (w169090 (D - E)).map (LinearMap.mulLeft k t) ≤ w169090 D :=
    Submodule.map_le_iff_le_comap.2 fun f hf => by
      simpa using w491780 ht hf
  have hrank {E : w385141 k L} {t : L} (w846707 : t ≠ 0) :
      finrank k ((w169090 (D - E)).map (LinearMap.mulLeft k t)) = w563048.V.v750528 (D - E) :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ w846707) _).finrank_eq.symm
  have hinf : (w169090 (D - D₁)).map (LinearMap.mulLeft k s) ⊓ (w169090 (D - D₂)).map (LinearMap.mulLeft k s') ≤
      (w169090 (D - D₁ - D₂)).map (LinearMap.mulLeft k (s * s')) := by
    rintro x ⟨⟨f, hf, rfl⟩, ⟨f', hf', hx⟩⟩
    simp only [LinearMap.mulLeft_apply] at hx ⊢
    have he : f' / s = f / s' := by
      rw [div_eq_div_iff h0 w918091, mul_comm, hx, mul_comm]
    refine ⟨f' / s, w459524.2 fun P => ?_, by rw [LinearMap.mulLeft_apply, ← hx]; field_simp⟩
    rcases w559697 P with h | h
    · have e : (D - D₁ - D₂) P = (D - D₂) P - D₁ P := by simp only [Finsupp.sub_apply]; ring
      rw [e, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact w459524.1 hf' P
    · rw [he, Finsupp.sub_apply, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact w459524.1 hf P
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq ((w169090 (D - D₁)).map (LinearMap.mulLeft k s))
    ((w169090 (D - D₂)).map (LinearMap.mulLeft k s'))
  have hi := (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le _ _)
  rw [hrank h0, hrank w918091] at hsup
  have d₁ := w795580 hs h0
  have d₂ := w795580 hs' w918091
  have e := w691504 hD
  simp only [map_sub] at hD
  have e₁ := w691504 (D := D - D₁) (by rw [map_sub]; omega)
  have e₂ := w691504 (D := D - D₂) (by rw [map_sub]; omega)
  have e₀ := w691504 (D := D) (by omega)
  simp only [map_sub] at e e₁ e₂
  refine (Submodule.eq_of_le_of_finrank_le (sup_le (hle hs) (hle hs')) ?_).symm
  change w563048.V.v750528 D ≤ _
  change _ ≤ w563048.V.v750528 _ at hi
  omega

end w439130.w250134

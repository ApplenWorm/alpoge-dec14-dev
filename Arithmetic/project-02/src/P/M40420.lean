import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w079773

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

omit [w030724 k F] in
private theorem w011034 (D : v211053 k F) (T : Finset (w877358 k F))
    (hT : ∀ Q, D Q < 0 → Q ∈ T) : D.w438562 = ∑ Q ∈ T, max 0 (-D Q) := by
  unfold v211053.w438562 Finsupp.sum
  rw [← Finset.sum_filter_of_ne (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega))),
    ← Finset.sum_filter_of_ne (s := T) (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega)))]
  congr 1
  ext Q
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h => ⟨hT Q h.2, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

omit [w030724 k F] in
private theorem w473896 {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) : t ≠ 0 := by
  simpa using ht 0

private theorem w297594 (hX : w675854) (hM : w458836) {t : F}
    (ht : ∀ c : k, t ≠ algebraMap k F c) (P : w877358 k F) :
    ∃ P' : w877358 k F, ∃ s : F, P' ≠ P ∧ (∀ c : k, s ≠ algebraMap k F c) ∧ 0 < P'.v121985 s := by
  obtain ⟨P₁, h₁⟩ := hX k F t ht
  by_cases hP : P₁ = P
  · have hti : ∀ c : k, t⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply ht c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    obtain ⟨P₂, h₂⟩ := hX k F t⁻¹ hti
    refine ⟨P₂, t⁻¹, ?_, hti, h₂⟩
    rintro rfl
    subst hP
    rw [P₁.w926864 hM (w473896 ht)] at h₂
    omega
  · exact ⟨P₁, t, hP, ht, h₁⟩

private theorem w534717 (hS : w056772) (hN : w666434) (hX : w675854)
    (hM : w458836) (hA : w290944) (hC : w620385) (P : w877358 k F) :
    ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.v121985 x < 0 ∧
      ∀ P' : w877358 k F, P' ≠ P → P'.v494659 0 x := by
  obtain ⟨t, ht, -⟩ := w030724.w059386 (k := k) (F := F)
  have htc : ∀ c : k, t ≠ algebraMap k F c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨P', s, hP', w890153, hs⟩ := w297594 hX hM htc P
  have hs0 := w473896 w890153
  obtain ⟨f, hf₁, hf₂⟩ := hS k F {P'} P (fun _ => s) (fun _ => P'.v121985 s + 1)
    (by simpa using hP'.symm)
  have w596599 : P'.v494659 (P'.v121985 s + 1) (f - s) := hf₁ P' (Finset.mem_singleton_self P')
  have hfm : P'.v494659 (P'.v121985 s) f := by
    have := hA k F P' (P'.v121985 s) (f - s) s (P'.w826404 (by omega) w596599) (Or.inr le_rfl)
    simpa using this
  have hfc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c = 0 := P'.w493646 hC (hc ▸ P'.w826404 (by omega) hfm)
    subst hc0
    rw [map_zero] at hc
    rw [hc, zero_sub] at w596599
    have := P'.w621548 hM w596599
    rw [neg_neg, P'.w428718 hs0] at this
    omega
  have hreg : ∀ Q : w877358 k F, Q ≠ P → Q.v494659 0 f := by
    intro Q hQ
    by_cases hQ' : Q = P'
    · subst hQ'
      exact Q.w826404 (by omega) hfm
    · exact hf₂ Q (by simpa using hQ') hQ
  refine ⟨f, hfc, ?_, hreg⟩
  by_contra hlt
  obtain ⟨c, hc⟩ := hN k F f fun Q => by
    by_cases hQ : Q = P
    · subst hQ
      exact Or.inr (by omega)
    · exact hreg Q hQ
  exact hfc c hc

omit [w030724 k F] in
private theorem w211554 {E : Type} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (x : F) :
    Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E =
      Module.finrank F E * Module.finrank (IntermediateField.adjoin k {x}) F := by
  set K := IntermediateField.adjoin k {x}
  let f := IsScalarTower.toAlgHom k F E
  have hL : K.map f = IntermediateField.adjoin k {algebraMap F E x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hL]
  rw [← Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K f).toRingEquiv
    (RingEquiv.refl E) (by ext; rfl), ← Module.finrank_mul_finrank K F E, mul_comm]

end w079773

open w079773 in
theorem w889788 : w796418 := by
  intro hR hD hS w512847 hN hX hM hA hC w126389 k F E _ _ _ _ _ _ _ _ _ _ P
  obtain ⟨x, hxc, hxP, hxr⟩ := w534717 hS hN hX hM hA hC P
  have hx0 := w473896 hxc
  set x' := algebraMap F E x with hx'
  have w479008 : ∀ c : k, x' ≠ algebraMap k E c := by
    intro c h
    apply hxc c
    apply (algebraMap F E).injective
    rw [← hx', h, IsScalarTower.algebraMap_apply k F E]
  have w235660 := w473896 w479008
  have w036682 : ∀ Q : w877358 k E, Q.v746011 F = P ↔ Q.v121985 x' < 0 := by
    intro Q
    constructor
    · intro hQ
      have hxR : x ∉ P.R := by
        rw [w126389 k F P x, P.w428718 hx0]
        omega
      have w202044 : x' ∉ Q.R := by
        intro h
        apply hxR
        rw [← hQ]
        exact ValuationSubring.mem_comap.mpr h
      rw [w126389 k E Q x', Q.w428718 w235660] at w202044
      omega
    · intro hQ
      rw [hR k F E Q x hx0] at hQ
      by_contra w713276
      have h1 := ((Q.v746011 F).w428718 hx0).mp (hxr _ w713276)
      have h2 : (0 : ℤ) ≤ (Q.w444202 F : ℤ) * (Q.v746011 F).v121985 x := by positivity
      omega
  have hfin : {Q : w877358 k E | Q.v121985 x' < 0}.Finite :=
    (w512847 k E x' w235660).subset fun Q hQ => ne_of_lt hQ
  refine ⟨hfin.toFinset, fun Q => by simp [w036682], ?_⟩
  obtain ⟨-, w921596⟩ := hD k F x hxc
  obtain ⟨-, w549245⟩ := hD k E x' w479008
  have w675870 : (v964276 k x).w438562 = -P.v121985 x := by
    rw [w011034 _ {P} fun Q hQ => ?_]
    · rw [Finset.sum_singleton, v432712 w512847 hx0]
      omega
    · rw [v432712 w512847 hx0] at hQ
      by_contra w713276
      have := (Q.w428718 hx0).mp (hxr Q (by simpa using w713276))
      omega
  have w772245 : (v964276 k x').w438562 = (∑ Q ∈ hfin.toFinset, (Q.w444202 F : ℤ)) * -P.v121985 x := by
    rw [w011034 _ hfin.toFinset fun Q hQ => by
      rw [v432712 w512847 w235660] at hQ; simpa using hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' : Q.v121985 x' < 0 := by simpa using hQ
    have hb : Q.v746011 F = P := (w036682 Q).mpr hQ'
    have h := hR k F E Q x hx0
    rw [hb, ← hx'] at h
    rw [v432712 w512847 w235660, h]
    rw [h] at hQ'
    rw [max_eq_right (by linarith)]
    ring
  have hm : (0 : ℤ) < -P.v121985 x := by omega
  have h := w772245
  have hfr := w211554 (k := k) (E := E) x
  rw [← hx'] at hfr
  rw [w549245, hfr, Nat.cast_mul, ← w921596, w675870] at h
  have key : ((∑ Q ∈ hfin.toFinset, Q.w444202 F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by
    push_cast
    exact (mul_right_cancel₀ hm.ne' h).symm
  exact_mod_cast key

end w439130.w902588

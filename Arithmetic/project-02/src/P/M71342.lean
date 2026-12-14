import P.M83051

namespace w439130.w902588

open scoped Classical

section Transport

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] [w030724 k E]

omit [w030724 k E] in
private theorem w717996 (Q : w877358 k E) (σ : E ≃ₐ[F] E) :
    (Q.v412612 (w205338.v438354 (k := k) σ)).v746011 F = Q.v746011 F := by
  apply w877358.w906786
  ext a
  simp [w877358.v746011, w877358.v412612, w205338.v438354, ValuationSubring.mem_comap]

omit [FiniteDimensional F E] [w030724 k F] in
private theorem w038374 (Q : w877358 k E) (σ : E ≃ₐ[F] E) :
    (Q.v412612 (w205338.v438354 (k := k) σ.symm)).v412612 (w205338.v438354 σ) = Q := by
  apply w877358.w906786
  ext a
  simp [w877358.v412612, w205338.v438354, ValuationSubring.mem_comap]

omit [Algebra k F] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] in
private theorem w656026 (hM : w458836) (Q : w877358 k E) {ι : Type} (s : Finset ι) (g : ι → E)
    (hg : ∀ i ∈ s, g i ≠ 0) : Q.v121985 (∏ i ∈ s, g i) = ∑ i ∈ s, Q.v121985 (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Q.v976526 hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k E Q _ _ (hg j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

end Transport

theorem w509820 : w144195 := by
  intro w105017 w646797 w586287 w351038 w912555 hM hA _ w326255 k F E _ _ _ _ _ _ _ _ _ _ _ Q Q' hQ
  by_contra w713276
  simp only [not_exists] at w713276
  let w059429 : Finset (w877358 k E) :=
    Finset.univ.image fun σ : E ≃ₐ[F] E => Q.v412612 (w205338.v438354 σ)
  have hmem : ∀ σ : E ≃ₐ[F] E, Q.v412612 (w205338.v438354 σ) ∈ w059429 :=
    fun σ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  have hbelow : ∀ R ∈ w059429, R.v746011 F = Q.v746011 F := by
    intro R hR
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hR
    exact w717996 Q σ
  have w445481 : Q' ∉ w059429 := by
    intro h
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp h
    exact w713276 σ hσ
  obtain ⟨S, hS, -⟩ := w105017 k F E (Q.v746011 F)
  obtain ⟨f, hf⟩ := w586287 k E S (fun R => if R ∈ w059429 then 1 else 0) (fun _ => 1)
  have w600333 : ∀ R ∈ w059429, R.v494659 1 (f - 1) := fun R hR => by
    simpa [hR] using hf R ((hS R).1 (hbelow R hR))
  have w893297 : Q'.v494659 1 f := by simpa [w445481] using hf Q' ((hS Q').1 hQ.symm)
  have w735137 : ∀ R, R.v746011 F = Q.v746011 F → R ∉ w059429 → R.v494659 1 f := fun R hR hR' => by
    simpa [hR'] using hf R ((hS R).1 hR)
  have w029106 : f ≠ 0 := by
    intro h0
    rcases w600333 _ (hmem 1) with h | h
    · rw [h0] at h
      norm_num at h
    · rw [h0, zero_sub, w877358.v755959 _ hM, w877358.v976526 _ hM] at h
      omega
  have hR1 : ∀ R : w877358 k E, R.v494659 0 (1 : E) := fun R => Or.inr (by rw [R.v976526 hM])
  have w238533 : ∀ R ∈ w059429, R.v121985 f = 0 := by
    intro R hR
    have h0 : R.v494659 0 f := by
      have := hA k E R 0 _ _ (R.w826404 (by norm_num) (w600333 R hR)) (hR1 R)
      rwa [sub_add_cancel] at this
    have w918091 : 0 ≤ R.v121985 f := h0.resolve_left w029106
    by_contra w183632
    have h1 : R.v494659 1 f := Or.inr (by omega)
    have h2 := R.w305260 hM hA h1 (w600333 R hR)
    rw [sub_sub_cancel] at h2
    rcases h2 with h | h
    · exact one_ne_zero h
    · rw [R.v976526 hM] at h
      omega
  have w359965 : ∀ R : w877358 k E, R.v746011 F = Q.v746011 F → 0 ≤ R.v121985 f := by
    intro R hR
    by_cases w981542 : R ∈ w059429
    · rw [w238533 R w981542]
    · have := (w735137 R hR w981542).resolve_left w029106
      omega
  have w595136 : Algebra.norm F f ≠ 0 := Algebra.norm_ne_zero_iff.mpr w029106
  obtain ⟨S', hS', hPN⟩ := w912555 k F E (Q.v746011 F) f w029106
  have w094430 : 1 ≤ (Q.v746011 F).v121985 (Algebra.norm F f) := by
    rw [hPN]
    calc (1 : ℤ) ≤ Q'.v121985 f := w893297.resolve_left w029106
      _ ≤ ∑ R ∈ S', R.v121985 f :=
        Finset.single_le_sum (f := fun R => R.v121985 f) (fun R hR => w359965 R ((hS' R).2 hR))
          ((hS' Q').1 hQ.symm)
  have w314142 : Q.v121985 (algebraMap F E (Algebra.norm F f)) = 0 := by
    rw [Algebra.norm_eq_prod_automorphisms, w656026 hM Q _ _ fun σ _ => (map_ne_zero σ).mpr w029106]
    apply Finset.sum_eq_zero
    intro σ _
    have h := (w351038 k E E (w205338.v438354 σ) (Q.v412612 (w205338.v438354 σ.symm)) f).1
    rw [w038374] at h
    have hσ : (w205338.v438354 (k := k) σ).σ f = σ f := rfl
    rw [hσ] at h
    rw [h]
    exact w238533 _ (hmem σ.symm)
  have w092302 : Q.w444202 F ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ : ∃ a : F, a ∉ (Q.v746011 F).R := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact (Q.v746011 F).ne_top (eq_top_iff.mpr fun a _ => h a)
    have hPa : ¬ (Q.v746011 F).v494659 0 a := fun h => ha ((w326255 k F _ a).2 h)
    have ha0 : a ≠ 0 := fun h => hPa (Or.inl h)
    have hQa : ¬ Q.v494659 0 (algebraMap F E a) :=
      fun h => ha (ValuationSubring.mem_comap.mpr ((w326255 k E Q _).2 h))
    have h2 := w646797 k F E Q a ha0
    rw [h0] at h2
    exact hQa (Or.inr (by simp at h2; omega))
  rw [w646797 k F E Q _ w595136] at w314142
  have h1 : (1 : ℤ) ≤ Q.w444202 F := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w092302
  nlinarith

end w439130.w902588

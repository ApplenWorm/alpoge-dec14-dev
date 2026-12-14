import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208

private theorem w978992 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : w569116 R g)
    (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show w569116.mk _ _ = w569116.mk _ _
  congr 1

private theorem w780106 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (ρ : R →+* R')
    (h : IsUnit (small g : R)) : IsUnit (small g : R') := by
  simpa using h.map ρ

private theorem w871088 {R : Type} [CommRing R] {g : ℕ} {D : w569116 R g} (hD : D.v225906) :
    D.w658876 ∈ (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) := by
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun i hi => Finset.mem_range.2 (hD.range i hi).2, hD.card⟩

theorem w924357 : w243519 := by
  classical
  intro w819663 w862524 w188411 w902584 w668883 R K _ _ _ _ _ g C hg w740289 hC
  have w107972 : ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).v225906 := fun R' _ ρ =>
    ((w819663.w814691 R g C hC).2.2.2.2.2.1 R' ρ).1
  choose P m w022361 using fun S : Finset ℕ => w188411 R g C S hg w740289 hC
  have w764588 : ∀ S : Finset ℕ, ∀ b b' : Fin (2 * g) → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
      IsUnit (MvPolynomial.aeval b (m S)) →
      (∀ i, MvPolynomial.aeval b (P S i) = 0 ∧ MvPolynomial.aeval b' (P S i) = 0) → b = b' := by
    intro S b b' hfst hu hP
    have w527186 : ∀ p : MvPolynomial (Fin (2 * g)) R,
        (MvPolynomial.aeval b p).fst = (MvPolynomial.aeval b' p).fst := by
      intro p
      have e := fun c : Fin (2 * g) → DualNumber K =>
        MvPolynomial.comp_aeval_apply c (TrivSqZeroExt.fstHom R K K) p
      simp only [TrivSqZeroExt.fstHom_apply] at e
      rw [e b, e b']
      simp only [hfst]
    have hu' : IsUnit (MvPolynomial.aeval b' (m S)) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ← w527186]
      exact TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hu
    obtain ⟨C₁, h₁⟩ := (w022361 S (DualNumber K) (algebraMap R (DualNumber K)) b).2 ⟨hu, fun i => (hP i).1⟩
    obtain ⟨C₂, h₂⟩ := (w022361 S (DualNumber K) (algebraMap R (DualNumber K)) b').2 ⟨hu', fun i => (hP i).2⟩
    refine w902584 (DualNumber K) g (C.map (algebraMap R (DualNumber K))) C₁ C₂ S (Ideal.span {DualNumber.eps}) b b'
      hg (w780106 (algebraMap R (DualNumber K)) w740289) (w107972 _ (algebraMap R (DualNumber K))) ?_ ?_ h₁ h₂
    · rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps]
      simp
    · intro h
      rw [Ideal.mem_span_singleton']
      refine ⟨TrivSqZeroExt.inl (b h - b' h).snd, ?_⟩
      ext <;> simp [hfst h]
  choose Z T w512847 hT using fun S => w668883 R K (Fin (2 * g)) (Fin (4 * g)) (P S) (m S) (w764588 S)
  set cells := (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) with w521530
  refine ⟨cells.biUnion (fun S => T S ∪ (Z S).biUnion
    (fun z => Finset.univ.image z ∪ {(MvPolynomial.aeval z (m S))⁻¹})), fun R' hR' => ?_⟩
  have hTS : ∀ S ∈ cells, (T S : Set K) ⊆ R' := fun S hS x hx =>
    hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_left _ hx⟩)
  have hmem : ∀ S ∈ cells, ∀ z ∈ Z S, (∀ i, z i ∈ R') ∧ (MvPolynomial.aeval z (m S))⁻¹ ∈ R' := by
    intro S hS z hz
    refine ⟨fun i => hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)⟩), hR'
      (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)⟩)⟩
  set w954241 := C.map (algebraMap R R') with w784561
  have w050337 : ∀ S ∈ cells, ∀ z : Fin (2 * g) → R', (fun i => (z i : K)) ∈ Z S → ∃ C', w954241.w869807 S z C' := by
    intro S hS z hz
    obtain ⟨w713276, hP0⟩ := (w512847 S _).1 hz
    have key : ∀ p : MvPolynomial (Fin (2 * g)) R,
        ((p.eval₂ (algebraMap R R') z : R') : K) = MvPolynomial.aeval (fun i => (z i : K)) p := fun p =>
      MvPolynomial.comp_aeval_apply z R'.val p
    refine (w022361 S R' (algebraMap R R') z).2 ⟨?_, fun i => Subtype.val_injective ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨_, (hmem S hS _ hz).2⟩ (Subtype.val_injective ?_)
      rw [Subalgebra.coe_mul, key, Subalgebra.coe_one]
      exact mul_inv_cancel₀ w713276
    · rw [key, hP0 i]
      simp
  let ι := Σ S : cells, {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1}
  have : ∀ S : cells, Finite {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1} := fun S =>
    Finite.of_injective (fun z => (⟨_, z.2⟩ : Z S.1)) (by
      intro z z' h
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val h) i))
  have : Finite ι := inferInstance
  choose D hD using fun a : ι => w050337 a.1.1 a.1.2 a.2.1 a.2.2
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, fun k => D (e.symm k), fun k => ⟨(e.symm k).2.1, ?_⟩, ?_⟩
  · rw [(hD (e.symm k)).1.2.2.1]
    exact hD (e.symm k)
  · intro L _ ρ S b D' hD'
    rw [w978992] at hD'
    have hS : S ∈ cells := by
      have h := w871088 hD'.1.2.1
      rwa [hD'.1.2.2.1] at h
    obtain ⟨hu, hP⟩ := (w022361 S L (ρ.comp (algebraMap R R')) b).1 ⟨D', hD'⟩
    obtain ⟨z, hz, rfl⟩ := hT S R' (hTS S hS) L ρ b hu.ne_zero hP
    let a : ι := ⟨⟨S, hS⟩, ⟨z, hz⟩⟩
    refine ⟨e a, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have h1 := ((w862524 R' g w954241 hg (w780106 (algebraMap R R') w740289) (w107972 R' _)).1 S z (D a) (hD a).1).2.2 L ρ
    rw [w784561, w978992] at h1
    exact ((w862524 L g (C.map (ρ.comp (algebraMap R R'))) hg (w780106 (ρ.comp (algebraMap R R')) w740289) (w107972 L _)).1 S (ρ ∘ z) _
      h1).2.1 D' hD'.1

end w439130.w705092.w541206.v476208

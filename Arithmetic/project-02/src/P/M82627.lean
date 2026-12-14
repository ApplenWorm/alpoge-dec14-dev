import P.M37035

noncomputable section

namespace w439130.w705092.Cone.w870639
open MvPolynomial Module w439130.V.w618655 w374723

private theorem w104209 {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (y : σ → A) (H : MvPolynomial σ ℤ) : f (aeval y H) = aeval (f ∘ y) H := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def w018265 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) :
    Polynomial R :=
  aeval (fun o : Option (Fin n) => o.elim Polynomial.X fun l => Polynomial.C (u l)) H

private theorem w839813 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (y : R) : (w018265 H u).eval y = aeval (fun o : Option (Fin n) => o.elim y u) H := by
  rw [w018265, ← Polynomial.coe_evalRingHom, w104209]
  congr 2
  funext o
  cases o <;> simp

private theorem w086402 {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (f : R →+* S) : (w018265 H u).map f = w018265 H (f ∘ u) := by
  rw [w018265, ← Polynomial.coe_mapRingHom, w104209]
  congr 2
  funext o
  cases o <;> simp

private theorem w416366 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) : w018265 H u = (optionEquivLeft ℤ (Fin n) H).map (aeval u).toRingHom := by
  rw [optionEquivLeft_apply, ← Polynomial.coe_mapRingHom, w104209]
  unfold w018265
  congr 2
  funext o
  cases o <;> simp

private theorem w777428 {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) (hu : AlgebraicIndependent ℚ u) (hH : H ≠ 0) :
    w018265 H u ≠ 0 := by
  intro h0
  apply hH
  apply (optionEquivLeft ℤ (Fin n)).injective
  rw [map_zero]
  ext k : 1
  have hk := congrArg (fun p : Polynomial R => p.coeff k) ((w416366 H u).symm.trans h0)
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
  rw [Polynomial.coeff_zero]
  have h1 : aeval u (MvPolynomial.map (algebraMap ℤ ℚ) ((optionEquivLeft ℤ (Fin n) H).coeff k)) =
      aeval u (0 : MvPolynomial (Fin n) ℚ) := by
    rw [aeval_map_algebraMap, hk, map_zero]
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hu h1, map_zero])

private theorem w840283 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (y : ι → A) (x : A) (g : ℕ) : w854558 g (f ∘ y) (f x) ↔ w854558 g y x := by
  have he : (fun o : Option ι => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option ι => o.elim x y := by
    funext o; cases o <;> rfl
  unfold w854558 w536890
  simp only [he, ← w104209, map_eq_zero_iff f hf]

private theorem w385598 {ι K : Type} [CommRing K] [Nontrivial K] (y : ι → K) (l : ι) {g : ℕ}
    (hg : 1 ≤ g) : w854558 g y (y l) := by
  classical
  refine ⟨X none - X (some l), ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option ι) ℤ => p.coeff (Finsupp.single none 1)) h
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le) |>.trans hg
  · have hsub : (X none - X (some l) : MvPolynomial (Option ι) ℤ).support ⊆
        {Finsupp.single none 1, Finsupp.single (some l) 1} := by
      intro m hm
      have := support_sub (Option ι) (X none : MvPolynomial (Option ι) ℤ) (X (some l)) hm
      simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    calc ∑ a ∈ (X none - X (some l) : MvPolynomial (Option ι) ℤ).support, ((X none - X (some l) :
          MvPolynomial (Option ι) ℤ).coeff a).natAbs
        ≤ ∑ a ∈ ({Finsupp.single none 1, Finsupp.single (some l) 1} : Finset (Option ι →₀ ℕ)),
          ((X none - X (some l) : MvPolynomial (Option ι) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 2 := by
          rw [Finset.sum_pair (by simp [Finsupp.single_eq_single_iff])]
          simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
      _ ≤ 2 ^ g := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

private theorem w142883 {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Set E) :
    IntermediateField.adjoin F (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin F S)) = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin F S).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, IntermediateField.subset_adjoin F S hx⟩, hx, rfl⟩

theorem w165104 (G : ℕ → ℕ) (hC : w242247 G) (s n : ℕ) (hns : n ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (τ : Fin n → K), IsTranscendenceBasis ℚ τ ∧
      (⊤ : IntermediateField ℚ K).FG ∧ ∃ (r : ℕ) (w : Fin r → K), r ≤ G s ∧ (∀ i, w854558 s τ (w i)) ∧
        (∀ a, w854558 s τ a → ∃ i, w i = a) ∧ gen w = ⊤ ∧
        ∀ (L : Type) [Field L] (ρ : K →+* L) (x : L), w854558 s (ρ ∘ τ) x → ∃ a, w854558 s τ a ∧ ρ a = x := by
  classical
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) ℚ))
  let w695615 : Fin n → Ω := algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) Ω ∘
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) ∘ X)
  have t1 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := MvPolynomial (Fin n) ℚ)
    (A := FractionRing (MvPolynomial (Fin n) ℚ)) (RingHom.ext_rat _ _)
  have t2 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := FractionRing (MvPolynomial (Fin n) ℚ)) (A := Ω)
    (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have w027995 : IsTranscendenceBasis ℚ w695615 :=
    ((IsTranscendenceBasis.mvPolynomial (Fin n) ℚ).algebraMap_comp
      (A := FractionRing (MvPolynomial (Fin n) ℚ))).algebraMap_comp
  let w092772 : w198150 := { K := Ω, τ := Fin n, y := w695615, indep := w027995.1 }
  have w753226 : {f : Ω | w854558 s w695615 f}.Finite := (hC w092772 s (by simpa [w092772] using hns)).1
  set W : Set Ω := {f : Ω | w854558 s w695615 f} with hW
  let w871030 : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ W
  have w727537 : ∀ l, w695615 l ∈ W := fun l => w385598 w695615 l (le_trans (Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) l.isLt))) hns)
  let τ : Fin n → w871030 := fun l => ⟨w695615 l, IntermediateField.subset_adjoin ℚ W (w727537 l)⟩
  have hinj : Function.Injective (w871030.val : w871030 →+* Ω) := w871030.val.injective
  have hbasis : IsTranscendenceBasis ℚ τ := IsTranscendenceBasis.of_comp w871030.val w871030.val.injective w027995
  have hsize : ∀ a : w871030, w854558 s τ a ↔ (a : Ω) ∈ W := fun a =>
    (w840283 (w871030.val : w871030 →+* Ω) hinj τ a s).symm
  have hfg : (⊤ : IntermediateField ℚ w871030).FG := IntermediateField.fg_def.2
    ⟨Subtype.val ⁻¹' W, w753226.preimage Subtype.val_injective.injOn, w142883 W⟩
  let w934579 : w198150 := { K := w871030, τ := Fin n, y := τ, indep := hbasis.1 }
  obtain ⟨w880090, w691510⟩ := hC w934579 s (by simpa [w934579] using hns)
  set w077334 : Set w871030 := {f : w871030 | w854558 s τ f} with w113956
  have w135102 : w077334 = Subtype.val ⁻¹' W := by ext a; exact hsize a
  let T := w880090.toFinset
  refine ⟨w871030, inferInstance, inferInstance, τ, hbasis, hfg, T.card, fun i => (T.equivFin.symm i : w871030), ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ w880090]; exact w691510
  · intro i
    exact (w880090.mem_toFinset).1 (T.equivFin.symm i).2
  · intro a ha
    exact ⟨T.equivFin ⟨a, w880090.mem_toFinset.2 ha⟩, by simp⟩
  · have hrange : Set.range (fun i => (T.equivFin.symm i : w871030)) = Subtype.val ⁻¹' W := by
      rw [← w135102]
      ext a
      constructor
      · rintro ⟨i, rfl⟩; exact (w880090.mem_toFinset).1 (T.equivFin.symm i).2
      · intro ha; exact ⟨T.equivFin ⟨a, w880090.mem_toFinset.2 ha⟩, by simp⟩
    show IntermediateField.adjoin ℚ _ = ⊤
    rw [hrange]
    exact w142883 W
  · intro L _ ρ x hx
    obtain ⟨H, w152520, w954584, w708344⟩ := hx
    have hp0 : w018265 H τ ≠ 0 := w777428 H τ hbasis.1 w152520
    have w027852 : ∀ y ∈ ((w018265 H τ).map (w871030.val : w871030 →+* Ω)).roots, y ∈ (w871030.val : w871030 →+* Ω).range := by
      intro y hy
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp0), Polynomial.IsRoot, w086402, w839813] at hy
      exact ⟨⟨y, IntermediateField.subset_adjoin ℚ W ⟨H, w152520, w954584, hy⟩⟩, rfl⟩
    have hcard : Multiset.card (w018265 H τ).roots = (w018265 H τ).natDegree := by
      have h1 := Polynomial.filter_roots_map_range_eq_map_roots (f := (w871030.val : w871030 →+* Ω)) hinj (w018265 H τ)
      rw [Multiset.filter_eq_self.2 w027852] at h1
      rw [← Multiset.card_map (w871030.val : w871030 →+* Ω), ← h1,
        IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ hinj]
    have w401770 : (w018265 H τ).map ρ ≠ 0 := Polynomial.map_ne_zero hp0
    have heq : (w018265 H τ).roots.map ρ = ((w018265 H τ).map ρ).roots :=
      Multiset.eq_of_le_of_card_le (Polynomial.map_roots_le w401770) (by
        rw [Multiset.card_map, hcard]
        exact (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    have hxr : x ∈ ((w018265 H τ).map ρ).roots := by
      rw [Polynomial.mem_roots w401770, Polynomial.IsRoot, w086402, w839813]
      exact w708344
    rw [← heq, Multiset.mem_map] at hxr
    obtain ⟨a, ha, rfl⟩ := hxr
    refine ⟨a, ⟨H, w152520, w954584, ?_⟩, rfl⟩
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, w839813] at ha
    exact ha

end w439130.w705092.Cone.w870639

module

public import P.M94041

@[expose] public section

noncomputable section

namespace w439130.V.w052580

open MvPolynomial Encodable w439130.V.w618655

private abbrev w066001 (p : v107705) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : w173926)
include hL

private lemma w088399 (p q : v107705) : w066001 (p ++ q) = w066001 p + w066001 q :=
  (hL p q).1

private lemma w520828 (p q : v107705) : w066001 (p.v121055 q) = w066001 p - w066001 q :=
  (hL p q).2.1

private lemma w261197 (p q : v107705) : w066001 (p.mul q) = w066001 p * w066001 q :=
  (hL p q).2.2.1

private lemma w975827 (p : v107705) : p.v450230 = true ↔ w066001 p = 0 :=
  (hL p p).2.2.2.2.1

end Laws

section w817985

private abbrev v324270 (N : ℕ) : Polynomial (MvPolynomial (Fin N) ℤ) →+* MvPolynomial ℕ ℤ :=
  Polynomial.eval₂RingHom (rename (Fin.val : Fin N → ℕ)).toRingHom (X N)

private def w072182 (N : ℕ) (c : v107705) : MvPolynomial (Fin N) ℤ :=
  (c.map fun m => (if m.1 then -1 else 1) *
    ((m.2.filter (· < N)).map fun i => if h : i < N then X ⟨i, h⟩ else 1).prod).sum

private lemma w039544 (N k : ℕ) (c : v107705) :
    w066001 (c.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      rename (Fin.val : Fin N → ℕ) (w072182 N c) * X N ^ k := by
  simp only [w066001, v107705.val, w072182, map_list_sum, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  have w728137 : rename (Fin.val : Fin N → ℕ) (((m.2.filter (· < N)).map
      fun i => if h : i < N then (X ⟨i, h⟩ : MvPolynomial (Fin N) ℤ) else 1).prod) =
      ((m.2.filter (· < N)).map X).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have : i < N := by simpa using (List.mem_filter.1 hi).2
    simp [this]
  simp only [Function.comp_apply, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate, map_mul, w728137]
  split_ifs <;> simp

private lemma w707764 (hL : w173926) {α : Type} (l : List α) (g : α → v107705) :
    w066001 (l.flatMap g) = (l.map fun x => w066001 (g x)).sum := by
  induction l with
  | nil => simp [v107705.val]
  | cons x l ih => rw [List.flatMap_cons, w088399 hL, ih, List.map_cons, List.sum_cons]

private lemma w362521 {R : Type} [CommRing R] (l : List (Polynomial R)) (n : ℕ)
    (h : ∀ p ∈ l, p.degree < n) : l.sum.degree < n := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

private lemma w137325 (hL : w173926) (N : ℕ) (w : List v107705) :
    ∃ W : Polynomial (MvPolynomial (Fin N) ℤ),
      W.Monic ∧ v324270 N W = w066001 (v107705.v730958 N w) := by
  refine ⟨Polynomial.X ^ w.length + (w.zipIdx.map fun c =>
    Polynomial.C (w072182 N c.1) * Polynomial.X ^ c.2).sum, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add (w362521 _ _ fun p hp => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    have hk : c.2 < w.length := by
      have := List.mem_zipIdx hc
      omega
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hk)
  · rw [v107705.v730958, show ∀ (x : Bool × List ℕ) (l : v107705), x :: l = [x] ++ l from fun _ _ => rfl,
      w088399 hL, w707764 hL]
    simp only [v324270, map_add, map_pow, map_list_sum, List.map_map, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    congr 1
    · simp [v107705.val, List.prod_replicate]
    · congr 1
      refine List.map_congr_left fun c _ => ?_
      rw [w039544]
      simp

private lemma w662458 (N : ℕ) (W : Polynomial (MvPolynomial (Fin N) ℤ))
    (hW : W.Monic) : ∃ w977970 : List (Polynomial (MvPolynomial (Fin N) ℤ)), w977970.prod = W ∧
      ∀ V ∈ w977970, V.Monic ∧ Irreducible (V.map (algebraMap (MvPolynomial (Fin N) ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ)))) := by
  classical
  induction h : W.natDegree using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases hd : W.natDegree = 0
  · exact ⟨[], by simp [hW.natDegree_eq_zero.1 hd], by simp⟩
  set F := FractionRing (MvPolynomial (Fin N) ℤ)
  have w428092 : (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)).natDegree = W.natDegree :=
    hW.natDegree_map _
  have w247376 : ¬ IsUnit (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) := by
    intro hu
    exact hd (by rw [← w428092]; exact Polynomial.natDegree_eq_zero_of_isUnit hu)
  obtain ⟨g, hg, w198414⟩ := WfDvdMonoid.exists_irreducible_factor w247376
    ((hW.map _).ne_zero)
  have : Fact (Irreducible g) := ⟨hg⟩
  set ϑ := AdjoinRoot.root g
  have w370961 : Polynomial.aeval ϑ W = 0 := by
    obtain ⟨q, hq⟩ := w198414
    have : Polynomial.aeval ϑ (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) = 0 := by
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rwa [Polynomial.aeval_map_algebraMap] at this
  have hint : IsIntegral (MvPolynomial (Fin N) ℤ) ϑ := ⟨W, hW, w370961⟩
  set m := minpoly (MvPolynomial (Fin N) ℤ) ϑ
  have hm : m.Monic := minpoly.monic hint
  have : Module.IsTorsionFree (MvPolynomial (Fin N) ℤ) (AdjoinRoot g) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ) F (AdjoinRoot g)]
    exact (algebraMap F (AdjoinRoot g)).injective.comp (IsFractionRing.injective _ F)
  obtain ⟨V, hV⟩ := minpoly.isIntegrallyClosed_dvd hint w370961
  have w108657 : V.Monic := by
    rw [hV] at hW
    exact hm.of_mul_monic_left hW
  have w795580 : V.natDegree < d := by
    have h1 : W.natDegree = m.natDegree + V.natDegree := by
      rw [hV]; exact hm.natDegree_mul w108657
    have h2 : 0 < m.natDegree := minpoly.natDegree_pos hint
    omega
  obtain ⟨w977970, hWs, w264725⟩ := ih _ w795580 V w108657 rfl
  refine ⟨m :: w977970, by rw [List.prod_cons, hWs, hV], ?_⟩
  intro V' hV'
  rcases List.mem_cons.1 hV' with rfl | hV'
  · refine ⟨hm, ?_⟩
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hint]
    exact minpoly.irreducible (IsIntegral.tower_top hint)
  · exact w264725 V' hV'


section w400415

attribute [local instance 2000] Ring.toIntAlgebra

variable {N : ℕ} (W : Polynomial (MvPolynomial (Fin N) ℤ))

private abbrev w400415 : Type := AdjoinRoot (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ))))

variable [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))]

private def w241101 (t : ℕ) : w400415 W :=
  if h : t < N then algebraMap (MvPolynomial (Fin N) ℤ) (w400415 W) (X ⟨t, h⟩)
  else if t = N then AdjoinRoot.root _ else 0

private lemma w734235 {t : ℕ} (h : t < N) :
    w241101 W t = algebraMap (MvPolynomial (Fin N) ℤ) (w400415 W) (X ⟨t, h⟩) := by
  simp [w241101, h]

private lemma w316809 :
    Function.Injective (algebraMap (MvPolynomial (Fin N) ℤ) (w400415 W)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) (w400415 W)]
  exact (algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)) (w400415 W)).injective.comp
    (IsFractionRing.injective _ _)

private lemma w780585 : CharZero (w400415 W) :=
  charZero_of_injective_algebraMap (w316809 W)

private lemma w429682 (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    aeval (w241101 W) (v324270 N Q) = Polynomial.aeval (AdjoinRoot.root _ : w400415 W) Q := by
  have hC : (aeval (w241101 W)).toRingHom.comp (rename (Fin.val : Fin N → ℕ)).toRingHom =
      algebraMap (MvPolynomial (Fin N) ℤ) (w400415 W) := by
    refine MvPolynomial.ringHom_ext (fun z => by simp) (fun i => ?_)
    simp [w241101, i.2]
  have h := congrArg (fun φ : Polynomial (MvPolynomial (Fin N) ℤ) →+* w400415 W => φ Q)
    (Polynomial.ringHom_ext (f := (aeval (w241101 W)).toRingHom.comp (v324270 N))
      (g := (Polynomial.aeval (AdjoinRoot.root _ : w400415 W)).toRingHom)
      (fun r => by
        have := congrArg (fun φ => φ r) hC
        simpa [v324270] using this)
      (by simp [v324270, w241101]))
  simpa using h

private lemma w661229 (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

omit [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))] in
private lemma w935710 (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    v324270 N Q ∈ supported ℤ (Set.Iio (N + 1)) := by
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  induction Q using Polynomial.induction_on with
  | C b => simpa [v324270] using hsub (w661229 b)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | monomial k b _ =>
    simp only [v324270, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    exact Subalgebra.mul_mem _ (hsub (w661229 b))
      (Subalgebra.pow_mem _ (X_mem_supported.2 (by simp)) _)

private lemma w694566 (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (N + 1))) :
    ∃ Q, v324270 N Q = f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    rcases Nat.lt_or_ge t N with w187204 | w187204
    · exact ⟨Polynomial.C (X ⟨t, w187204⟩), by simp [v324270]⟩
    · have : t = N := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨Polynomial.X, by simp [v324270, this]⟩
  | algebraMap z => exact ⟨Polynomial.C (C z), by simp [v324270]⟩
  | add x y _ _ hx hy =>
    obtain ⟨w413276, rfl⟩ := hx
    obtain ⟨w565278, rfl⟩ := hy
    exact ⟨w413276 + w565278, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w413276, rfl⟩ := hx
    obtain ⟨w565278, rfl⟩ := hy
    exact ⟨w413276 * w565278, map_mul _ _ _⟩

private lemma w650981 (hW : W.Monic) (f : MvPolynomial ℕ ℤ)
    (hf : f ∈ supported ℤ (Set.Iio (N + 1))) (h0 : aeval (w241101 W) f = 0) :
    v324270 N W ∣ f := by
  obtain ⟨Q, rfl⟩ := w694566 f hf
  rw [w429682,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
  refine map_dvd _ ?_
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hW]
  have hinj : Function.Injective (Polynomial.map (algebraMap (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)))) :=
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
  refine hinj ?_
  rw [Polynomial.map_modByMonic _ hW, Polynomial.map_zero]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (hW.map _)).2 h0

private lemma w810105 (κ : w400415 W) :
    ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio N) ∧ p ∈ supported ℤ (Set.Iio (N + 1)) ∧
      aeval (w241101 W) D ≠ 0 ∧ aeval (w241101 W) D * κ = aeval (w241101 W) p := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective κ
  obtain ⟨b, hb, w523364⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  refine ⟨rename Fin.val b, v324270 N Q, ?_, ?_, ?_, ?_⟩
  · exact w661229 b
  · exact w935710 Q
  · have : aeval (w241101 W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (w400415 W) b := by
      have := w429682 W (Polynomial.C b)
      simpa [v324270] using this
    rw [this]
    exact fun h => nonZeroDivisors.ne_zero hb
      ((map_eq_zero_iff _ (w316809 W)).1 h)
  · have h1 : aeval (w241101 W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (w400415 W) b := by
      have := w429682 W (Polynomial.C b)
      simpa [v324270] using this
    rw [h1, w429682,
      ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)), w523364,
      AdjoinRoot.aeval_eq, Algebra.smul_def, map_mul]
    rfl

end w400415

section w399965

variable {a n : ℕ} (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ))
  [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
    (FractionRing (MvPolynomial (Fin (a + n)) ℤ)))))]

attribute [local instance] w780585
attribute [local instance 2000] Ring.toIntAlgebra

private def w663116 : Fin a ⊕ Fin n → w400415 W := fun i =>
  w241101 W (Sum.elim (fun i : Fin a => (i : ℕ)) (fun j : Fin n => a + j) i)

private lemma w782944 : w663116 W =
    algebraMap (MvPolynomial (Fin (a + n)) ℤ) (w400415 W) ∘ X ∘ finSumFinEquiv := by
  funext i
  rcases i with i | j
  · change w241101 W i = _
    rw [w734235 W (by omega)]
    rfl
  · change w241101 W (a + j) = _
    rw [w734235 W (by omega)]
    rfl

private lemma w620449 : AlgebraicIndependent ℚ (w663116 W) := by
  have : IsScalarTower ℤ ℚ (w400415 W) := IsScalarTower.of_algebraMap_eq fun z => by simp
  have w512847 : AlgebraicIndependent ℤ (w663116 W) := by
    rw [w782944]
    exact ((MvPolynomial.algebraicIndependent_X (R := ℤ) (σ := Fin (a + n))).map'
      (f := IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin (a + n)) ℤ) (w400415 W))
      (w316809 W)).comp _ finSumFinEquiv.injective
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  exact w512847.extendScalars ℚ

private lemma w880652 (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (a + n + 1))) :
    aeval (w241101 W) f ∈ gen fun o : Option (Fin a ⊕ Fin n) =>
      o.elim (AdjoinRoot.root _ : w400415 W) (w663116 W) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    refine IntermediateField.subset_adjoin _ _ ?_
    rcases Nat.lt_or_ge t (a + n) with w187204 | w187204
    · rcases Nat.lt_or_ge t a with w630299 | w630299
      · exact ⟨some (Sum.inl ⟨t, w630299⟩), by simp [w663116]⟩
      · refine ⟨some (Sum.inr ⟨t - a, by omega⟩), ?_⟩
        simp only [Option.elim_some, w663116, Sum.elim_inr, aeval_X]
        congr 1
        omega
    · have : t = a + n := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨none, by simp [this, w241101]⟩
  | algebraMap z => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma w011543 : (gen fun o : Option (Fin a ⊕ Fin n) =>
    o.elim (AdjoinRoot.root _ : w400415 W) (w663116 W)) = ⊤ := by
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨D, p, hD, hp, hD0, w238492⟩ := w810105 W κ
  have hD' : D ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hD
  have : κ = aeval (w241101 W) p / aeval (w241101 W) D := by
    rw [eq_div_iff hD0, mul_comm]
    exact w238492
  rw [this]
  exact div_mem (w880652 W p hp) (w880652 W D hD')

private lemma w394343 (hW : W.Monic) :
    IsAlgebraic (gen (w663116 W)) (AdjoinRoot.root _ : w400415 W) := by
  have hmem : ∀ r : MvPolynomial (Fin (a + n)) ℤ,
      algebraMap _ (w400415 W) r ∈ gen (w663116 W) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C z =>
      have : algebraMap (MvPolynomial (Fin (a + n)) ℤ) (w400415 W) (C z) = (z : w400415 W) := by
        simp
      rw [this]
      exact intCast_mem _ z
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨finSumFinEquiv.symm i, ?_⟩)
      rw [w782944]
      simp
  let φ := (algebraMap (MvPolynomial (Fin (a + n)) ℤ) (w400415 W)).codRestrict
    (gen (w663116 W)) hmem
  refine ⟨W.map φ, (hW.map φ).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (gen (w663116 W)) (w400415 W)).comp φ =
      algebraMap (MvPolynomial (Fin (a + n)) ℤ) (w400415 W) := RingHom.ext fun r => rfl
  rw [this, ← Polynomial.aeval_def,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

end w399965

attribute [local instance 2000] Ring.toIntAlgebra in
private lemma w430738 (hP : w417568) (hA : w572412) (a n : ℕ)
    (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ)) (hW : W.Monic)
    (hirr : Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) :
    ∃ P : w706430, w066001 P.1 = v324270 (a + n) W ∧ P.check a (a + n) = true := by
  have : Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) := ⟨hirr⟩
  have : CharZero (w400415 W) := w780585 W
  obtain ⟨J, A, hcomp⟩ := hA (w400415 W) a n (w663116 W) (AdjoinRoot.root _)
    (w620449 W) (w394343 W hW) (w011543 W)
  exact hP (w400415 W) a n (w241101 W) (v324270 (a + n) W) (w935710 W)
    (by
      rw [w429682,
        ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (w650981 W hW) (w810105 W) J A hcomp

private lemma w012151 (hL : w173926) (c : List w706430) :
    w066001 (c.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (c.map fun P => w066001 P.1).prod := by
  induction c with
  | nil => simp [v107705.val]
  | cons P c ih => simp [w261197 hL, ih]

private lemma w302381 (hL : w173926) (hP : w417568) (hA : w572412) (a n : ℕ)
    (w : List v107705) :
    ∃ c, w058978 (a, n, w) c = true := by
  obtain ⟨W, hW, w299935⟩ := w137325 hL (a + n) w
  obtain ⟨w977970, w728137, hWs⟩ := w662458 (a + n) W hW
  have hP : ∀ V ∈ w977970, ∃ P : w706430, w066001 P.1 = v324270 (a + n) V ∧
      P.check a (a + n) = true := fun V hV => w430738 hP hA a n V (hWs V hV).1 (hWs V hV).2
  obtain ⟨c, hc1, w009678⟩ : ∃ c : List w706430, c.map (fun P => w066001 P.1) =
      w977970.map (v324270 (a + n)) ∧ ∀ P ∈ c, P.check a (a + n) = true := by
    clear w728137 hWs
    induction w977970 with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons V w977970 ih =>
      obtain ⟨P, h1, h2⟩ := hP V List.mem_cons_self
      obtain ⟨c, hc1, w009678⟩ := ih fun V' h => hP V' (List.mem_cons_of_mem _ h)
      refine ⟨P :: c, by simp [h1, hc1], ?_⟩
      intro P' hP'
      rcases List.mem_cons.1 hP' with rfl | hP'
      · exact h2
      · exact w009678 P' hP'
  refine ⟨c, ?_⟩
  simp only [w058978, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, w009678⟩
  rw [w975827 hL, w520828 hL, sub_eq_zero, w012151 hL, hc1, ← map_list_prod,
    w728137, w299935]

end w817985

theorem w902372 : w602876 := by
  intro hP hL hA i
  rcases h : (decode i : Option (ℕ × ℕ × List v107705)) with _ | ⟨a, n, w⟩
  · exact ⟨0, by simp [w030219, h]⟩
  · obtain ⟨c, hc⟩ := w302381 hL hP hA a n w
    exact ⟨encode c, by simp [w030219, h, hc]⟩

end w439130.V.w052580

import P.M95212
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.K
open MvPolynomial Module Set
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem w780236 {y : ι → Ω} {P : MvPolynomial ι k} : P ∈ w001567 k y ↔ aeval y P = 0 := RingHom.mem_ker
theorem w115400 {I : Ideal (MvPolynomial ι k)} (hI : I.IsPrime) {P} (h : P ∈ I) (h0 : P ≠ 0) : ∃ R ∈ I, Irreducible R :=
  (hI.exists_mem_prime_of_ne_bot fun e => h0 (e.le h)).imp fun _ h => ⟨h.1, h.2.irreducible⟩
omit [Fintype ι] in
theorem w992408 {R P : MvPolynomial σ k} (h : R ∣ P) (h0 : P ≠ 0) (l : σ) : R.degreeOf l ≤ P.degreeOf l := by
  obtain ⟨Q, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
  exact Nat.le_add_right _ _
omit [Fintype ι] in
theorem w148471 (f : τ → σ) (P : MvPolynomial τ k) {l : σ} (h : ∀ a, f a ≠ l) : (rename f P).degreeOf l = 0 := by
  classical
  refine not_not.1 (mt mem_vars_iff_degreeOf_ne_zero.2 fun m => ?_)
  obtain ⟨a, -, e⟩ := Finset.mem_image.1 (vars_rename _ _ m)
  exact h a e
omit [Fintype ι] in
theorem w295069 (F : Type) [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω] (z : ι → Ω)
    (P : MvPolynomial ι k) : aeval z P ∈ adjoin F (range z) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k F]; exact IntermediateField.algebraMap_mem _ _
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p i a => rw [map_mul, aeval_X]; exact mul_mem a (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
omit [Fintype ι] in
theorem w851393.v074346 {t : σ → Ω} {a : Ω} (φ : Ω →ₐ[k] Ω') (h : w851393 k (φ ∘ t) (φ a)) : w851393 k t a := by
  rw [w851393, range_comp, ← AlgHom.map_adjoin] at h
  exact IsAlgebraic.of_ringHom_of_comp_eq (φ.subalgebraMap _).toRingHom φ.toRingHom h (φ.subalgebraMap_surjective _)
    φ.injective rfl
theorem w869395 [CharZero k] [Fintype σ] (hT : 1 ≤ T) (hS : w943908 S T) (y : Option σ → MvPolynomial ι k)
    (hy : ∀ a, (y a).totalDegree ≤ T) {z : ι → Ω} (hz : Top S z) (hi : AlgebraicIndependent k fun a => aeval z (y (some a)))
    (ha : ∀ i, w851393 k (fun a => aeval z (y (some a))) (z i)) : ∃ R : MvPolynomial (Option σ) k, Irreducible R ∧
      R.totalDegree ≤ (Fintype.card ι + 1) * T ^ Fintype.card ι ∧ ∀ P, aeval (fun a => aeval z (y a)) P = 0 ↔ R ∣ P := by
  classical
  obtain ⟨P₀, p1, p0⟩ : ∃ P : MvPolynomial (Option σ) k, aeval (fun a => aeval z (y a)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    have := (w390991.1 (algebraicIndependent_iff.2 h)).trans ((w768924 fun a => (w013115 z _).trans ha).trans (w476043 _))
    rw [Fintype.card_option] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  obtain ⟨R, w575353, hR⟩ := w115400 (I := w001567 k fun a => aeval z (y a)) (RingHom.ker_isPrime _) (w780236.2 p1) p0
  rw [w780236] at w575353
  have cd : ∀ l : Option σ, Fintype.card {b // b ≠ l} = Fintype.card σ := fun l => by simp
  have w269440 := (w290733 (y := fun a => aeval z (y a)) none (w390991.2 ((Nat.cast_le.2 (cd none).le).trans ((w390991.1 hi).trans
    (w768924 (t := fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) fun a =>
      w179986 (fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) ⟨some a, Option.some_ne_none a⟩)))) hR w575353).1
  refine ⟨R, hR, Finset.sup_le fun m hm => ?_, fun P => ⟨w269440 P, fun ⟨Q, e⟩ => by rw [e, map_mul, w575353, zero_mul]⟩⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  refine (Finset.sum_le_card_nsmul _ _ (T ^ Fintype.card ι) fun l _ => (monomial_le_degreeOf l hm).trans ?_).trans
    (Nat.mul_le_mul_right _ (by
      rw [Finset.card_univ, Fintype.card_option]
      exact Nat.succ_le_succ (Nat.cast_le.1 ((w390991.1 hi).trans ((w768924 fun a => w013115 z _).trans (w476043 z))))))
  by_cases d : R.degreeOf l = 0
  · exact d.trans_le (Nat.zero_le _)
  have w281353 : AlgebraicIndependent k fun b : {b // b ≠ l} => aeval z (y b) := algebraicIndependent_iff.2 fun P hP =>
    by_contra fun n => d (Nat.le_zero.1 ((w992408 (w269440 (rename Subtype.val P) (by rwa [aeval_rename]))
      (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) l).trans_eq
        (w148471 _ _ fun a => a.2)))
  have al : ∀ i, w851393 k (fun b : {b // b ≠ l} => aeval z (y b)) (z i) := fun i => by_contra fun n => by
    have := (w390991.1 (AlgebraicIndependent.option_iff.2 ⟨w281353, n⟩)).trans ((w768924 (t := fun a => aeval z (y (some a))) (by
      rintro (_ | b); exacts [ha i, (w013115 z _).trans ha])).trans (w476043 _))
    rw [Fintype.card_option, cd] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  let φ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  obtain ⟨F, _, _, _, _, f1, f2⟩ := (w290733 (y := φ ∘ fun a => aeval z (y a)) l (w281353.map' φ.injective) hR
    (by rw [w955610.w803503.v713420, w575353, map_zero])).2
  obtain ⟨_, w207706⟩ := w862551 hT hS (fun b : {b // b ≠ l} => y b) (fun b => hy b) (hz.map φ)
    (fun i => by simp only [w955610.w803503.v713420]; exact (al i).map φ) F fun b => by rw [w955610.w803503.v713420]; exact f1 b b.2
  have mem := w295069 F (φ ∘ z) (y l)
  rw [w955610.w803503.v713420] at mem
  have := (minpoly.natDegree_le (⟨_, mem⟩ : adjoin F (range (φ ∘ z)))).trans w207706
  rw [IntermediateField.minpoly_eq] at this
  exact f2.ge.trans this
theorem v049081 {T : ℕ} (hT : 2 ≤ T) (n : ℕ) : (n + 1) * T ^ n ≤ T ^ (2 * n) := by
  rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hT)

theorem w028583 : v511044 := fun ι κ _ _ => ⟨2 * Fintype.card ι, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, w630743, w367541⟩ := v059528 (k := w687479) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (w630743.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, w674330, w399631⟩ := v059528 (k := w687479) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (w390991.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((w390991.1 w630743).trans (w768924 fun a => w179986
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, w080042⟩ := w869395 (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz w674330 fun i => by simpa using w399631 (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have w379032 : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) w687479,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (w367541 l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f w379032 fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((w992408 ((w080042 (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ w379032
        (e.trans (map_zero _).symm))) a).trans_eq (w148471 _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (v049081 hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (w080042 _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩

theorem w223679 (F : Type) [Field F] [Algebra F Ω] [Algebra F Ω'] [IsAlgClosed Ω] : Nonempty (algebraicClosure F Ω' →ₐ[F] Ω) :=
  ⟨IsAlgClosed.lift⟩
omit [Fintype ι] in
theorem v710062 [IsAlgClosed Ω] {z : ι → Ω'} (e : σ → ι) (hi : AlgebraicIndependent k (z ∘ e)) (ha : ∀ i, w851393 k (z ∘ e) (z i))
    {t : σ → Ω} (ht : AlgebraicIndependent k t) : ∃ z' : ι → Ω, w001567 k z' = w001567 k z ∧ z' ∘ e = t ∧ ∀ i, w851393 k t (z' i) := by
  let g : adjoin k (range (z ∘ e)) →ₐ[k] Ω := (IntermediateField.val _).comp (hi.aevalEquivField.symm.trans ht.aevalEquivField).toAlgHom
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (adjoin k (range (z ∘ e))) Ω := .of_algebraMap_eq fun c => (g.commutes c).symm
  obtain ⟨j⟩ := w223679 (Ω := Ω) (Ω' := Ω') (adjoin k (range (z ∘ e)))
  let v := (algebraicClosure (adjoin k (range (z ∘ e))) Ω').val.restrictScalars k
  let y : ι → algebraicClosure (adjoin k (range (z ∘ e))) Ω' := fun i =>
    ⟨z i, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (ha i))⟩
  have e1 : j.restrictScalars k ∘ y ∘ e = t := funext fun a => by
    have := j.commutes (hi.aevalEquivField (algebraMap (MvPolynomial σ k) _ (X a)))
    refine (congrArg j (Subtype.ext ?_)).trans (this.trans ?_)
    · exact ((hi.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _)).symm
    · exact (congrArg (fun x => (ht.aevalEquivField x : Ω)) (hi.aevalEquivField.symm_apply_apply _)).trans
        ((ht.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _))
  refine ⟨j.restrictScalars k ∘ y, (w955610.w803503.w879837 _ y).trans (w955610.w803503.w879837 v y).symm, e1, fun i => ?_⟩
  rw [← e1]
  exact (w851393.v074346 (t := y ∘ e) (a := y i) v (ha i)).map (j.restrictScalars k)
theorem w052834 [CharZero k] (hT : 2 ≤ T) (hS : w943908 S T) (s : Finset (Ideal (MvPolynomial ι k)))
    (hs : ↑s ⊆ (Ideal.span S).minimalPrimes) : s.card ≤ T ^ (2 * Fintype.card ι) := by
  classical
  obtain ⟨K, _, _, _, x, hx⟩ := w955610.D.v779970 (k := k) (ι := ι) Ideal.isPrime_bot
  have h := fun I : Finset ι => v939934 (one_le_two.trans hT) hS (fun i : I => X i.1)
    (fun i => (totalDegree_X _).trans_le (by omega)) fun i : I => x i
  refine (Finset.card_le_card (t := Finset.univ.biUnion fun I => (finite_of_encard_le_coe (h I)).toFinset.image (w001567 k))
    fun Q hQ => ?_).trans ((Finset.card_biUnion_le_card_mul _ _ (T ^ Fintype.card ι) fun I _ => Finset.card_image_le.trans
      (Nat.cast_le.1 ((Finite.encard_eq_coe_toFinset_card _).ge.trans (h I)))).trans ?_)
  · obtain ⟨L, _, _, _, z, rfl⟩ := w955610.D.v779970 (hs hQ).1.1
    obtain ⟨I, -, w674330, w399631⟩ := v059528 (k := k) z (J := ∅) algebraicIndependent_empty_type
    obtain ⟨z', a, b, c⟩ := v710062 (z := z) ((↑) : I → ι) w674330 w399631 ((algebraicIndependent_iff.2 fun P h => hx.le (w780236.2 h)).comp
      ((↑) : I → ι) Subtype.val_injective)
    exact Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, Finset.mem_image.2 ⟨z', (Finite.mem_toFinset _).2
      ⟨v013735.2 (by rw [a]; exact hs hQ), by simp only [aeval_X]; exact b, c⟩, a⟩⟩
  · rw [Finset.card_univ, Fintype.card_finset, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hT _)
theorem w847240 : w792351 := fun ι _ => ⟨2 * Fintype.card ι, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, w052834 hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (v013735.1 hz), fun a ha => by
      haveI : (w001567 w687479 a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := w001567 w687479 a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := w955610.D.v779970 hQ.1.1
      exact ⟨L, _, _, ‹_›, z, v013735.2 hQ, le⟩⟩⟩

end
end w901613.K

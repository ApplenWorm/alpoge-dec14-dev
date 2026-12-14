import P.M65272
import P.M98927
import P.M99259
import P.M90400
set_option autoImplicit false

noncomputable section
namespace w258468.w194106.Y
open MvPolynomial IntermediateField Set GT
open w955610 (w001567)
open Fintype (card)
section fields
variable {k F K L σ τ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K]
theorem v509008 {z : σ → K} {P : MvPolynomial σ k} : P ∈ w001567 k z ↔ aeval z P = 0 := Iff.rfl
theorem w879837 {z : σ → K} {x : σ → F} (h : w001567 k z ≤ w001567 k x) (f : τ → σ) : w001567 k (z ∘ f) ≤ w001567 k (x ∘ f) := fun P m => by
  rw [v509008, ← aeval_rename] at m ⊢
  exact h m
theorem w220534 [IsAlgClosed k] {a : K} (h : IsAlgebraic k a) : ∃ c, algebraMap k K c = a :=
  minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
theorem ext [IsAlgClosed F] [Finite τ] {η' : σ → K} {η : σ → F} (h : w001567 k η' = w001567 k η) (x' : τ → K) {A : MvPolynomial (σ ⊕ τ) k} (hA : A ∉ w001567 k (Sum.elim η' x')) :
    ∃ x : τ → F, w001567 k (Sum.elim η' x') ≤ w001567 k (Sum.elim η x) ∧ A ∉ w001567 k (Sum.elim η x) := by
  obtain ⟨K₀, _, _, w009972, j, j', rfl, rfl⟩ := w955610.w288298.v927822 h
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (σ ⊕ τ) k → MvPolynomial τ K₀, ∀ (M : Type) [Field M] [Algebra k M] (i : K₀ →ₐ[k] M) (y : τ → M) B,
      eval₂ i.toRingHom y (t B) = aeval (Sum.elim (i ∘ w009972) y) B := ⟨aeval (Sum.elim (C ∘ w009972) X), fun M _ _ i y B => by
    induction B using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
    | mul_X p l hp =>
      rw [map_mul, eval₂_mul, hp, map_mul, aeval_X, aeval_X]
      cases l <;> simp⟩
  let _ := j.toRingHom.toAlgebra
  let _ := j'.toRingHom.toAlgebra
  have : (w001567 K₀ x').IsPrime := RingHom.ker_isPrime _
  have a : t A ∉ vanishingIdeal K₀ (zeroLocus F (w001567 K₀ x')) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    exact fun m => hA ((ht K j x' A).symm.trans m)
  obtain ⟨x, hx⟩ := not_forall.1 a
  obtain ⟨m, n⟩ := not_imp.1 hx
  exact ⟨x, fun B b => (ht F j' x B).symm.trans (m _ ((ht K j x' B).trans b)), fun b => n ((ht F j' x A).trans b)⟩
theorem w650654 (w641148 : w756626.w710439) [IsAlgClosed F] [Finite σ] [Finite τ] {η : σ → F} {ξ : τ → F} {I : Ideal (MvPolynomial (σ ⊕ τ) k)} (a : I ≤ w001567 k (Sum.elim η ξ))
    (b : ∀ A ∈ w001567 k η, rename Sum.inl A ∈ I) (c : ∀ x, I ≤ w001567 k (Sum.elim η x) → w001567 k (Sum.elim η ξ) ≤ w001567 k (Sum.elim η x)) : w001567 k (Sum.elim η ξ) ∈ I.minimalPrimes := by
  refine ⟨⟨RingHom.ker_isPrime _, a⟩, fun q ⟨p, l⟩ l' A m => by_contra fun n => ?_⟩
  obtain ⟨E, _, _, _, _, _, -, h⟩ := w641148 k F
  obtain ⟨z, rfl⟩ := (h (σ ⊕ τ)).1 q p
  rw [← Sum.elim_comp_inl_inr z] at n l l'
  obtain ⟨x, u, v⟩ := ext (η := η) (le_antisymm (w879837 l' Sum.inl) fun B m => by
    have := l (b B m)
    rwa [v509008, aeval_rename] at this) _ n
  exact v (c x (l.trans u) m)
theorem v940843 (ζ : σ → F) {W : IntermediateField k F} (le : W ≤ adjoin k (range ζ)) (w492572 : W ≠ ⊥) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (z : σ → K) (i : W →ₐ[k] K) (u : W),
    w001567 k z = w001567 k ζ ∧ adjoin k (range z) = ⊤ ∧ ¬ ∃ c, algebraMap k K c = i u := by
  obtain ⟨u, m, n⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 w492572)
  let z : σ → adjoin k (range ζ) := fun i => ⟨ζ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨adjoin k (range ζ), inferInstance, inferInstance, z, inclusion le, ⟨u, m⟩, Ideal.ext fun P => ?_,
    w803620.w852492.w887455 _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨z i, ⟨i, rfl⟩, rfl⟩)), fun ⟨c, e⟩ => n (mem_bot.2 ⟨c, congrArg Subtype.val e⟩)⟩
  rw [v509008, v509008, show aeval ζ P = (adjoin k (range ζ)).val (aeval z P) from (comp_aeval_apply z (adjoin k (range ζ)).val P).symm, map_eq_zero (adjoin k (range ζ)).val]
variable [Algebra F L] [Algebra k L] [IsScalarTower k F L]
theorem w910061 (j : K →ₐ[k] L) (li : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) {z : σ → K} {x : σ → F} (h : w001567 k z ≤ w001567 k x)
    {P : MvPolynomial σ F} (hP : aeval (j ∘ z) P = 0) : eval x P = 0 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (((LinearMap.ker (aeval z : _ →ₐ[k] K).toLinearMap).liftQ (aeval x : _ →ₐ[k] F).toLinearMap fun Q m => h m).comp
    (aeval z : _ →ₐ[k] K).toLinearMap.quotKerEquivRange.symm.toLinearMap)
  have e : ∀ Q : MvPolynomial σ k, l (aeval z Q) = aeval x Q := fun Q => by
    have := LinearMap.congr_fun hl ⟨aeval z Q, Q, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    exact this.trans (congrArg _ (LinearMap.quotKerEquivRange_symm_apply_image (aeval z : _ →ₐ[k] K).toLinearMap Q ⟨Q, rfl⟩))
  let ψ := Module.Basis.ofVectorSpace k K
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (li _ ψ ψ.linearIndependent))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L →ₗ[F] F, ∀ v, Λ (j v) = l v := ⟨(Finsupp.linearCombination F (l ∘ ψ)).comp r, LinearMap.congr_fun (ψ.ext (f₁ :=
    (((Finsupp.linearCombination F (l ∘ ψ)).comp r).restrictScalars k).comp j.toLinearMap) (f₂ := l) fun b => by
      have := LinearMap.congr_fun hr (Finsupp.single b 1)
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Function.comp_apply, LinearMap.id_apply] at this
      simp [this])⟩
  have : ∀ P : MvPolynomial σ F, Λ (aeval (j ∘ z) P) = eval x P := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial m c =>
      have a : aeval (j ∘ z) (monomial m c) = c • j (aeval z (monomial m (1 : k))) := by simp [aeval_monomial, Algebra.smul_def, map_finsuppProd]
      rw [a, map_smul, hΛ, e]
      simp [aeval_monomial, eval_monomial]
  rw [← this, hP, map_zero]
theorem w201548 (j : K →ₐ[k] L) (z : σ → K) (P : MvPolynomial σ k) : aeval (j ∘ z) (MvPolynomial.map (algebraMap k F) P) = j (aeval z P) :=
  (aeval_map_algebraMap F _ P).trans (comp_aeval_apply z j P).symm
variable [IsAlgClosed k] [CharZero k]
theorem v037707 (down : w803620.w825979) [Finite σ] (j : K →ₐ[k] L) (w465623 : ∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) (w : σ → K)
    (g : w909576 F (adjoin F (range (j ∘ w)))) {u : K} (u0 : ¬ ∃ c, algebraMap k K c = u) (hu : j u ∈ adjoin F (range (j ∘ w))) :
    w909576 k (adjoin k (range w)) ∧ adjoin k (range w) ≠ ⊥ := by
  rw [range_comp, ← w803620.w669288.w971542] at g hu
  refine ⟨?_, fun z => u0 (w220534 (by_contra fun n => ?_))⟩
  · have f := essFiniteType_iff.2 (fg_adjoin_of_finite (F := k) (finite_range w))
    generalize adjoin k (range w) = W at g f
    let j' : W →ₐ[k] adjoin F (j '' W) := ⟨(j.comp W.val : W →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, a.2, rfl⟩, fun c => Subtype.ext ((j.comp W.val).commutes c)⟩
    have t : adjoin F (range j') = ⊤ := w803620.w852492.w887455 _ _ (adjoin.mono _ _ _ fun _ ⟨a, m, e⟩ => ⟨j' ⟨a, m⟩, ⟨_, rfl⟩, e⟩)
    obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' k W
    have i0 : AlgebraicIndependent k (W.val ∘ y) := hy.1.map' (f := W.val) Subtype.val_injective
    have i : AlgebraicIndependent F (j' ∘ y) := AlgebraicIndependent.of_comp (adjoin F (j '' W)).val (w465623 ι (W.val ∘ y) i0)
    exact down k F _ W j' (fg_top_iff.2 f) ⟨t, (i.isTranscendenceBasis_iff_isAlgebraic.2 (w803620.w897264.v784864 j' hy t)).cardinalMk_eq_trdeg.symm.trans hy.cardinalMk_eq_trdeg⟩ g
  · have a := algebraicIndependent_unique_type_iff.1 (w465623 Unit (fun _ => u) (algebraicIndependent_unique_type_iff.2 n))
    rw [z, ← adjoin_empty, w803620.w669288.w971542, image_empty, adjoin_empty] at hu
    obtain ⟨c, e⟩ := mem_bot.1 hu
    exact a (e ▸ isAlgebraic_algebraMap c : IsAlgebraic F (j u))
omit [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Field L] in
variable (F) in
theorem up (w401430 : w803620.w357598) [IsAlgClosed F] (f : w803620.v021549 k K) : ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L) (j : K →ₐ[k] L),
    (∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) ∧
    ∀ (ι : Type) [Finite ι] (z : ι → K) (P : MvPolynomial ι F), aeval (j ∘ z) P = 0 ↔ ∀ x : ι → F, w001567 k z ≤ w001567 k x → eval x P = 0 := by
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 k K f F
  have li := (w401430.1 k F L K j f (fun a h => mem_bot.2 (w220534 h)) fr).2.1
  refine ⟨L, _, _, _, ‹_›, j, fun ι y h => algebraicIndependent_iff.2 fun P e => MvPolynomial.funext fun x => ?_, fun ι _ z P => ⟨fun e x h => w910061 j li h e, fun h => ?_⟩⟩
  · rw [map_zero]
    exact w910061 j li (fun Q m => by rw [algebraicIndependent_iff.1 h Q m]; exact zero_mem _) e
  have p : (w001567 F (j ∘ z)).IsPrime := RingHom.ker_isPrime _
  have l : (w001567 k z).map (MvPolynomial.map (algebraMap k F)) ≤ w001567 F (j ∘ z) := Ideal.map_le_iff_le_comap.2 fun Q m => (w201548 j z Q).trans (by rw [v509008.1 m, map_zero])
  refine p.radical_le_iff.2 l ((vanishingIdeal_zeroLocus_eq_radical (K := F) _).le fun x m => h x fun Q n => ?_)
  exact (aeval_map_algebraMap F x Q).symm.trans (m _ (Ideal.mem_map_of_mem _ n))
end fields
open E291425 (w687479)
open w756626
open w930540 (w536022)
variable {K σ μ : Type} [Field K] [Algebra w687479 K] {g : ℕ}
theorem v485831 (w455305 : w316072) (o : 1 ≤ g) {P : MvPolynomial (Option Empty) w687479} (p : v071449 g P) {κ : Empty → K} {a a' : K} (h : aeval (·.elim a κ) P = 0) (h' : aeval (·.elim a' κ) P ≠ 0) :
    ∃ c, w536022 (U 1 g) c ∧ algebraMap w687479 K c = a := by
  have e : ∀ b : K, (fun o : Option Empty => o.elim b κ) = fun _ => b := fun b => funext fun o => by
    cases o with
    | none => rfl
    | some x => exact x.elim
  rw [e] at h h'
  have v : ∀ b : K, Polynomial.aeval b (aeval (fun _ => Polynomial.X) P : Polynomial w687479) = aeval (fun _ => b) P := fun b => by
    rw [comp_aeval_apply]
    simp only [Polynomial.aeval_X]
  obtain ⟨c, rfl⟩ := w220534 (k := w687479) (a := a) ⟨_, fun z => h' (by rw [← v, z, map_zero]), (v a).trans h⟩
  have i : (fun _ : Option Empty => ()).Injective := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨c, (w455305 w687479 Unit Empty g (by simpa using o)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => h' ?_, p.w876644 o i, (algebraMap w687479 K).injective ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, map_zero, ← h]
    exact comp_aeval_apply _ (Algebra.ofId w687479 K) P
theorem lift {a : MvPolynomial σ K} (d : a.totalDegree ≤ g) (h : ∀ α, ∃ c, w536022 g c ∧ algebraMap w687479 K c = a.coeff α) : ∃ b, v071449 g b ∧ MvPolynomial.map (algebraMap w687479 K) b = a := by
  classical
  choose c n e using h
  have i := (algebraMap w687479 K).injective
  have : MvPolynomial.map (algebraMap w687479 K) (∑ α ∈ a.support, monomial α (c α)) = a := by
    simp only [map_sum, map_monomial, e]
    exact a.as_sum.symm
  refine ⟨_, ⟨?_, fun α => ?_⟩, this⟩
  · rw [totalDegree, ← support_map_of_injective _ i, this]
    exact d
  · rw [i ((coeff_map _ _ α).symm.trans ((congrArg (·.coeff α) this).trans (e α).symm))]
    exact n α
theorem fin (w296653 : w126738) (w712678 : w314714) [Fintype σ] [Fintype μ] (cd : card σ + card (σ ⊕ μ) ≤ g) (o : 2 ≤ g) {I : Ideal (MvPolynomial σ w687479)} (hI : w020736 g I) {z : σ → K}
    (mp : w001567 w687479 z ∈ I.minimalPrimes) {a : Option μ → MvPolynomial σ w687479} (ha : ∀ l, v071449 g (a l)) (a0 : aeval z (a none) ≠ 0) {w : μ → K}
    (hw : ∀ i, aeval z (a none) * w i = aeval z (a (some i))) {Q : MvPolynomial μ w687479} (q0 : Q ∉ w001567 w687479 w) (hQ : v071449 g Q) (F : IntermediateField ℚ w687479)
    (hF : ∀ l α, (a l).coeff α ∈ F) (h : ∀ y : μ → w687479, (∀ i, y i ∈ F) → w001567 w687479 w ≤ w001567 w687479 y → eval y Q = 0) :
    ∃ P ∉ w001567 w687479 z, v071449 (U 71 g) P ∧ ∀ y : σ → w687479, (∀ i, y i ∈ F) → I ≤ w001567 w687479 y → eval y P = 0 := by
  have c0 := Fintype.card_sum (α := σ) (β := μ)
  have l1 := w187501 25 g
  have w079641 := w187501 60 g
  have w166225 := w187501 69 g
  have m768693 := (w712678 K σ μ g (by omega)).2.1 I hI
  have w942729 : w179820 (U 60 g) (Sum.elim z w) := ((w712678 K σ (σ ⊕ μ) (U 25 g) (by omega)).1 z _ ⟨by omega, m768693 _ mp⟩ fun l => by
    cases l with
    | inl i => exact w677186 z (by omega) i
    | inr i => exact ⟨_, _, (ha _).mono l1, (ha _).mono l1, a0, hw i⟩).mono (w018871 le_rfl)
  obtain ⟨P, p0, hP, w269440⟩ := ((w712678 K σ μ (U 69 g) (by omega)).2.2.1 _ mp.1.1).1
  refine ⟨P, p0, hP.mono (w018871 le_rfl), fun y m l => by_contra fun n => ?_⟩
  have gp : ∀ A, v071449 (U 69 g) A → aeval y A = 0 → A ∈ w001567 w687479 z := fun A s e => by_contra fun c => by
    obtain ⟨B, rfl⟩ := w269440 A c s
    exact n ((map_mul (aeval y) A B).trans (by rw [e, zero_mul]))
  have : (w001567 w687479 y).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, w246276, lq⟩ := Ideal.exists_minimalPrimes_le l
  have s : w943200 (U 69 g) z y := (w997872.self z).w942729 ⟨(mp.2 w246276.1 ((m768693 q w246276).le fun A u v => gp A (v.mono w185369) (lq u))).trans lq, gp⟩
  obtain ⟨w', s'⟩ := (w296653 w687479 σ μ (U 60 g) (by omega) inferInstance).1 K z y w (s.v034485 (w018871 le_rfl))
  have le : w001567 w687479 (Sum.elim z w) ≤ w001567 w687479 (Sum.elim y w') := w942729.2.le fun A u v => (s' A v).1 u
  have w253539 : aeval y (a none) ≠ 0 := fun e => a0 ((s _ ((ha _).mono w166225)).2 e)
  have w616670 : ∀ l, aeval y (a l) ∈ F := fun l => eval₂_mem (fun α _ => hF l α) m
  have w518276 : ∀ i, w' i ∈ F := fun i => by
    have := @le (rename Sum.inl (a none) * X (Sum.inr i) - rename Sum.inl (a (some i))) (by
      rw [v509008, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.2 (hw i))
    rw [v509008, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm] at this
    exact (eq_div_of_mul_eq w253539 this : w' i = _) ▸ div_mem (w616670 _) (w616670 _)
  have := (s' _ ((hQ.mono w079641).w876644 (by omega) Sum.inr_injective)).2 (by rw [aeval_rename]; exact h w' w518276 (w879837 le Sum.inr))
  rw [aeval_rename] at this
  exact q0 this
open w258468.W in
theorem w375114 (u : ∀ i g, U i g ≤ w199358 7 ((20 + 1) * i) g) {C₁ C₂ C₃ : ℕ → ℕ} (b₁ : ∀ s, C₁ s ≤ w199358 8 (100 ^ 1) s) (b₂ : ∀ s, C₂ s ≤ w199358 7 (100 ^ 4) s) (b₃ : ∀ s, C₃ s ≤ w199358 19 (100 ^ 2) s) :
    ∃ g₀ g₂ g₄ : ℕ → ℕ, ∀ s, 3 * (s + C₁ s * s) + C₁ s + 4 ≤ g₀ s ∧ U 1 (C₂ (U 25 (g₀ s)) + U 25 (g₀ s)) ≤ g₂ s ∧ C₃ (U 35 (g₂ s)) + U 35 (g₂ s) ≤ g₄ s ∧
      U 71 (g₄ s) ≤ w199358 19 (100 ^ 3) s := by
  refine ⟨_, _, _, fun s => ⟨le_rfl, le_rfl, le_rfl, ?_⟩⟩
  have a : w488775 19 100 s (C₁ s) := (w488775.v987712 (j := 0) (b₁ s) .v570375).mono
  have a0 : w488775 19 105 s (3 * (s + C₁ s * s) + C₁ s + 4) := .v639272 (.add (.mul .v952775 (.add .v570375 (.mul a .v570375))) a.mono)
  generalize 3 * (s + C₁ s * s) + C₁ s + 4 = g₀ at a0
  have a1 : w488775 19 1000 s (U 25 g₀) := (w488775.v987712 (u 25 g₀) a0).mono
  generalize U 25 g₀ = g₁ at a1
  have n : w488775 19 2 s (100 ^ 4) := .pow .v952775 .v952775
  have a2 : w488775 19 1002 s (C₂ g₁) := w488775.v480059 (k := 18) ((b₂ g₁).trans (w235323 (by omega) le_rfl le_rfl)) a1 n.mono
  have a3 : w488775 19 2000 s (U 35 (U 1 (C₂ g₁ + g₁))) := (w488775.v987712 (u 35 _) (w488775.v987712 (u 1 _) (a2.add a1.mono))).mono
  generalize U 35 (U 1 (C₂ g₁ + g₁)) = g₃ at a3
  have w560602 : w488775 19 12000 s (C₃ g₃) := (w488775.v987712 (b₃ g₃) a3).mono
  exact (w488775.v987712 (u 71 _) (w560602.add a3.mono)).mono
end w258468.w194106.Y

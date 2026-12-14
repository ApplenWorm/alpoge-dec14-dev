module
public import P.M14220
public import P.M31816
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private def w362175 (g M D : ℕ) : Submodule ℂ (w034115 g) :=
  Submodule.span ℂ {F | F ∈ w666587 g M ∧ ∃ e < D, w912376 e F}

private theorem w759098 {M A B : ℕ} (h : A ≤ B) : w362175 g M A ≤ w362175 g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem w207002 {M D e : ℕ} {F : w034115 g} (hF : F ∈ w666587 g M)
    (hd : w912376 e F) (he : e < D) : F ∈ w362175 g M D :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem w364046 (g M : ℕ) : w362175 g M 0 = ⊥ := by
  rw [w362175, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem w919517 (g M D : ℕ) : w362175 g M (D + 1) = w362175 g M D ⊔ w104117 g M D := by
  rw [w362175, w362175, w104117, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one D), hd⟩
    · exact ⟨hF, D, Nat.lt_add_one D, hd⟩

private theorem w044122 {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (w104117 g M d) ∧
      Module.finrank ℂ (w104117 g M d) ≤ C * (d + 1) ^ n) (D : ℕ) :
    FiniteDimensional ℂ (w362175 g M D) ∧ Module.finrank ℂ (w362175 g M D) ≤ D * (C * D ^ n) := by
  induction D with
  | zero =>
    rw [w364046]
    exact ⟨inferInstance, by simp⟩
  | succ D ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨w539228, hle'⟩ := hC D
    rw [w919517]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : D ^ n ≤ (D + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ D) n
    calc Module.finrank ℂ (w362175 g M D) + Module.finrank ℂ (w104117 g M D)
        ≤ D * (C * D ^ n) + C * (D + 1) ^ n := add_le_add hle hle'
      _ ≤ D * (C * (D + 1) ^ n) + C * (D + 1) ^ n := by gcongr
      _ = (D + 1) * (C * (D + 1) ^ n) := by ring

private theorem w846016 {M A B : ℕ} {F G : w034115 g} (hF : F ∈ w362175 g M A)
    (hG : G ∈ w362175 g M B) : F * G ∈ w362175 g M (A + B) := by
  have h : w362175 g M A * w362175 g M B ≤ w362175 g M (A + B) := by
    rw [w362175, w362175, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', w681963, hd'⟩, rfl⟩
    exact w207002 (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem w049080 (g M : ℕ) : (1 : w034115 g) ∈ w362175 g M 1 :=
  w207002 (one_mem _) (by simpa using w817499 (g := g) 1) Nat.zero_lt_one

private theorem w915785 {M D : ℕ} {F : w034115 g} (hF : F ∈ w362175 g M D) (a : ℕ) :
    F ^ a ∈ w362175 g M (D * a + 1) := by
  induction a with
  | zero => simpa using w049080 g M
  | succ a ih =>
    rw [pow_succ]
    have h := w846016 ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem w934388 {M : ℕ} {F : w034115 g} (hF : F ∈ w544918 g M) :
    ∃ D, F ∈ w362175 g M D := by
  rw [w544918] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨D, G, hG, rfl⟩ := w047631 g M F hF
    exact ⟨D, Submodule.sum_mem _ fun d hd => w207002 (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (w049080 g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (w759098 (Nat.le_add_right A B) hA)
      (w759098 (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, w846016 hA hB⟩

private theorem w924701 {M : ℕ} (N : w841679 g M) (i : w594081 g) :
    N.v489398 i ∈ w362175 g M 2 :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (w207002 (w343485 M a) (w246717 M a) one_lt_two)

private theorem w621773 {M : ℕ} (N : w841679 g M) (k : ℕ)
    (f : w594081 g → Fin (k + 1)) :
    ∏ i, N.v489398 i ^ (f i : ℕ) ∈ w362175 g M (Fintype.card (w594081 g) * (2 * k + 1) + 1) := by
  classical
  have key : ∀ s : Finset (w594081 g),
      ∏ i ∈ s, N.v489398 i ^ (f i : ℕ) ∈ w362175 g M (s.card * (2 * k + 1) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w049080 g M
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have w462571 : N.v489398 a ^ (f a : ℕ) ∈ w362175 g M (2 * k + 1) :=
        w759098 (by have := (f a).is_lt; omega) (w915785 (w924701 N a) (f a))
      have h := w846016 w462571 ih
      refine w759098 (le_of_eq ?_) h
      ring
  exact key Finset.univ

private theorem w031021 {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (w104117 g M d) ∧
      Module.finrank ℂ (w104117 g M d) ≤ C * (d + 1) ^ Fintype.card (w574215 g))
    (N : w841679 g M) {ι : Type*} [Fintype ι] (y : ι → w034115 g)
    (hy : ∀ i, y i ∈ w544918 g M)
    (hind : ∀ p : ι → MvPolynomial (w594081 g) ℂ,
      ∑ i, MvPolynomial.aeval N.v489398 (p i) * y i = 0 → ∀ i, p i = 0) :
    Fintype.card ι ≤ C * (2 * Fintype.card (w594081 g) + 1) ^ Fintype.card (w594081 g) := by
  classical
  choose D hD using fun i => w934388 (hy i)
  set k := ∑ i, D i with hk
  set m := Fintype.card (w594081 g) with hm
  set n := Fintype.card (w574215 g) with hn
  have hmn : m = n + 1 := by simp [hm, hn]
  set L := m * (2 * k + 1) + 1 + k with hL
  let v : (w594081 g → Fin (k + 1)) × ι → w034115 g := fun p => (∏ i, N.v489398 i ^ (p.1 i : ℕ)) * y p.2
  have w573381 : ∀ p, v p ∈ w362175 g M L := fun p =>
    w846016 (w621773 N k p.1)
      (w759098 (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ p.2)) (hD p.2))
  let e : (w594081 g → Fin (k + 1)) → (w594081 g →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    let q : ι → MvPolynomial (w594081 g) ℂ := fun i => ∑ f, MvPolynomial.monomial (e f) (c (f, i))
    have hq : ∑ i, MvPolynomial.aeval N.v489398 (q i) * y i = 0 := by
      rw [← hc, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Algebra.smul_def,
        mul_assoc]
      simp [e, v]
    have h := congrArg (fun r : MvPolynomial (w594081 g) ℂ => r.coeff (e p.1)) (hind q hq p.2)
    simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff] using h
  obtain ⟨hfin, hle⟩ := w044122 hC L
  have hw : LinearIndependent ℂ (fun p => (⟨v p, w573381 p⟩ : w362175 g M L)) :=
    LinearIndependent.of_comp (w362175 g M L).subtype hli
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have w862522 : L ≤ (2 * m + 1) * (k + 1) := by rw [hL]; nlinarith
  have h1 : (k + 1) ^ m * Fintype.card ι ≤ C * L ^ m := by
    calc (k + 1) ^ m * Fintype.card ι ≤ L * (C * L ^ n) := hcard.trans hle
      _ = C * L ^ m := by rw [hmn, pow_succ]; ring
  have h2 : C * L ^ m ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hpos : 0 < (k + 1) ^ m := by positivity
  have h3 : (k + 1) ^ m * Fintype.card ι ≤ (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by
    calc (k + 1) ^ m * Fintype.card ι ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := h1.trans h2
      _ = (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

universe u in
private theorem w264655 {P : Type*} {A : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [CharZero P] [CommRing A] [IsDomain A] [Algebra P A]
    (hinj : Function.Injective (algebraMap P A)) (hint : ∀ a : A, IsIntegral P a) (n : ℕ)
    (w725415 : ∀ (ι : Type u) [Fintype ι] (y : ι → A),
      (∀ p : ι → P, ∑ i, p i • y i = 0 → ∀ i, p i = 0) → Fintype.card ι ≤ n) :
    Module.Finite P A := by
  classical
  have w748681 : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective A _
  have hPL : Function.Injective (algebraMap P (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq P A (FractionRing A)]
    exact w748681.comp hinj
  have : FaithfulSMul P (FractionRing A) := (faithfulSMul_iff_algebraMap_injective _ _).2 hPL
  let _ : Algebra (FractionRing P) (FractionRing A) := FractionRing.liftAlgebra P _
  have : CharZero (FractionRing P) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective P (FractionRing P))
  have hfd : FiniteDimensional (FractionRing P) (FractionRing A) := by
    refine Module.rank_lt_aleph0_iff.1
      ((rank_le (n := n) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) s
    choose z hz using hb
    have w055743 : algebraMap A (FractionRing A) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hc := w725415 s (fun x => z x x.2) fun p hp x => ?_
    · simpa using hc
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_zero]
    refine Fintype.linearIndependent_iff.1 hs (fun x => algebraMap P (FractionRing P) (p x)) ?_ x
    have h1 := congrArg (algebraMap A (FractionRing A)) hp
    rw [map_sum, map_zero] at h1
    apply mul_right_injective₀ w055743
    simp only [mul_zero, Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def (p x), map_mul, hz x x.2, Algebra.smul_def (b : A) (x : FractionRing A),
      ← IsScalarTower.algebraMap_apply P A (FractionRing A),
      IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing A), Algebra.smul_def]
    ring
  have : Module.Finite P (integralClosure P (FractionRing A)) :=
    IsIntegralClosure.finite P (FractionRing P) (FractionRing A) (integralClosure P (FractionRing A))
  let ψ : A →ₗ[P] integralClosure P (FractionRing A) :=
    { toFun := fun a => ⟨algebraMap A (FractionRing A) a, (hint a).map (IsScalarTower.toAlgHom P A _)⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun r a => Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply P A (FractionRing A)]) }
  have hψ : Function.Injective ψ := fun a b hab => w748681 (congrArg Subtype.val hab)
  have : IsNoetherian P A := isNoetherian_of_ker_bot ψ (LinearMap.ker_eq_bot.2 hψ)
  exact Module.IsNoetherian.finite P A

private theorem w635870 {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (w104117 g M d) ∧
      Module.finrank ℂ (w104117 g M d) ≤ C * (d + 1) ^ Fintype.card (w574215 g))
    (N : w841679 g M)
    (hν : ∀ y ∈ w544918 g M, ∃ ν : Polynomial (MvPolynomial (w594081 g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.v489398).toRingHom y ν = 0) :
    Algebra.FiniteType ℂ (w544918 g M) := by
  classical
  have w706294 : ∀ i, N.v489398 i ∈ w544918 g M := fun i =>
    Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (w343485 M a)) _
  let φ : MvPolynomial (w594081 g) ℂ →ₐ[ℂ] w544918 g M :=
    MvPolynomial.aeval fun i => (⟨N.v489398 i, w706294 i⟩ : w544918 g M)
  have hcomp : (w544918 g M).val.comp φ = MvPolynomial.aeval N.v489398 :=
    MvPolynomial.algHom_ext fun i => by simp [φ]
  have w169502 : ∀ p, (φ p : w034115 g) = MvPolynomial.aeval N.v489398 p := fun p =>
    congrArg (fun ψ : MvPolynomial (w594081 g) ℂ →ₐ[ℂ] w034115 g => ψ p) hcomp
  have w946672 : Function.Injective φ := by
    intro p q hpq
    have h := congrArg (fun a : w544918 g M => (a : w034115 g)) hpq
    simp only [w169502] at h
    exact N.w188392 h
  let _ : Algebra (MvPolynomial (w594081 g) ℂ) (w544918 g M) := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (w594081 g) ℂ) (w544918 g M) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hint : ∀ a : w544918 g M, IsIntegral (MvPolynomial (w594081 g) ℂ) a := by
    intro a
    obtain ⟨ν, w295639, w000881⟩ := hν a a.2
    refine ⟨ν, w295639, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ ν (algebraMap (MvPolynomial (w594081 g) ℂ) (w544918 g M))
      (w544918 g M).val.toRingHom a
    have w062830 : (w544918 g M).val.toRingHom.comp (algebraMap (MvPolynomial (w594081 g) ℂ) (w544918 g M)) =
        (MvPolynomial.aeval N.v489398).toRingHom :=
      RingHom.ext w169502
    change (w544918 g M).val.toRingHom
      (Polynomial.eval₂ (algebraMap (MvPolynomial (w594081 g) ℂ) (w544918 g M)) a ν) = 0
    rw [h1, w062830]
    exact w000881
  have : Module.Finite (MvPolynomial (w594081 g) ℂ) (w544918 g M) :=
    w264655 w946672 hint _ fun ι _ y hy => by
      refine w031021 hC N (fun i => (y i : w034115 g)) (fun i => (y i).2) fun p hp => hy p ?_
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, MulMemClass.coe_mul]
      exact congrArg (· * (y i : w034115 g)) (w169502 (p i))
  exact Algebra.FiniteType.trans (S := MvPolynomial (w594081 g) ℂ) inferInstance inferInstance

theorem w291004 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    Algebra.FiniteType ℂ (w544918 g M) := by
  obtain ⟨N⟩ := w648893 hL
  obtain ⟨C, hC⟩ := w158116 hL
  refine w635870 hC N fun y hy => ?_
  obtain ⟨ν, δ, w295639, -, w000881, -⟩ := w841679.w128204 hL N y hy
  exact ⟨ν, w295639, w000881⟩

theorem w659823 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Algebra.FiniteType ℂ (w544918 g M) := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w291004 (w140021 M hM w646646 h4)⟩

private abbrev w795744 (g M : ℕ) : Subalgebra ℚ (w034115 g) :=
  Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))

private theorem w548793 {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (w794249 M) (8 * M ^ 2) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
  rw [w794249]
  convert h using 3
  push_cast
  ring

private theorem w104900 {M : ℕ} (hM : 0 < M) (k : IntermediateField.adjoin ℚ {w794249 M}) :
    (k : ℂ) ∈ Algebra.adjoin ℚ {w794249 M} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((w548793 hM).isIntegral (by positivity)).tower_top.isAlgebraic]
  exact k.2

private theorem w916438 {M : ℕ} {S : Subalgebra ℚ (w034115 g)}
    (hS : algebraMap ℂ (w034115 g) (w794249 M) ∈ S) {k : ℂ} (hk : k ∈ Algebra.adjoin ℚ {w794249 M}) :
    algebraMap ℂ (w034115 g) k ∈ S := by
  induction hk using Algebra.adjoin_induction with
  | mem k hk => rwa [Set.mem_singleton_iff.1 hk]
  | algebraMap q =>
    rw [← IsScalarTower.algebraMap_apply]
    exact S.algebraMap_mem q
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

private theorem w448893 {M : ℕ} (hM : 0 < M) {T : Set (w034115 g)} (hT : T ⊆ w666587 g M)
    {y : w034115 g} (hy : y ∈ w666587 g M) (hyT : y ∈ Submodule.span ℂ T) :
    y ∈ Submodule.span (IntermediateField.adjoin ℚ {w794249 M}) T := by
  classical
  set K := IntermediateField.adjoin ℚ {w794249 M}
  obtain ⟨b, w108647, w477261, hli⟩ := exists_linearIndependent K T
  by_contra hnot
  rw [← w477261] at hnot
  have hyb : y ∉ b := fun h => hnot (Submodule.subset_span h)
  have w382661 : LinearIndepOn K id (insert y b) := (linearIndepOn_id_insert hyb).2 ⟨hli, hnot⟩
  have hmem : ∀ x : (insert y b : Set (w034115 g)), (x : w034115 g) ∈ w666587 g M := by
    rintro ⟨x, hx | hx⟩
    · exact hx ▸ hy
    · exact hT (w108647 hx)
  have hC : LinearIndepOn ℂ id (insert y b) := w502087 hM _ _ hmem w382661
  refine ((linearIndepOn_id_insert hyb).1 hC).2 ((Submodule.span_le.2 fun x hx => ?_) hyT)
  have hx : x ∈ Submodule.span K b := w477261 ▸ Submodule.subset_span hx
  exact Submodule.span_le_restrictScalars K ℂ b hx

private theorem w897482 {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {y : B} {m : ℕ}
    (c : ℕ → B) (hc : ∀ i, c i ∈ integralClosure R B) (hy : y ^ m = ∑ i ∈ Finset.range m, c i * y ^ i) :
    IsIntegral R y := by
  let c' : Fin m → integralClosure R B := fun j => -⟨c j, hc j⟩
  have hyA : IsIntegral (integralClosure R B) y := by
    refine ⟨Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c'), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [hy, Finset.sum_range, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    change c j * y ^ (j : ℕ) + ((-⟨c j, hc j⟩ : integralClosure R B) : B) * y ^ (j : ℕ) = 0
    rw [NegMemClass.coe_neg, neg_mul, add_neg_cancel]
  exact isIntegral_trans y hyA

private theorem w978066 {M : ℕ} (hM : 0 < M) (N : w841679 g M)
    (hν : ∀ y ∈ w544918 g M, ∃ ν : Polynomial (MvPolynomial (w594081 g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.v489398).toRingHom y ν = 0)
    {y : w034115 g} (hy : y ∈ w666587 g M) : y ∈ integralClosure (w795744 g M) (w034115 g) := by
  classical
  obtain ⟨ν, w295639, w000881⟩ := hν y (Algebra.subset_adjoin hy)
  set m := ν.natDegree
  have w545610 : (w795744 g M : Set (w034115 g)) ⊆ w666587 g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact w343485 M a)
  have w365541 : ∀ p : MvPolynomial (w594081 g) ℂ,
      MvPolynomial.aeval N.v489398 p ∈ Submodule.span ℂ (w795744 g M : Set (w034115 g)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span (one_mem _))
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      have hf : N.v489398 i ∈ Submodule.span ℂ (w795744 g M : Set (w034115 g)) :=
        Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Algebra.subset_adjoin ⟨a, rfl⟩))
      have h := Submodule.mul_mem_mul hp hf
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem ha hb
  let T : Set (w034115 g) := {z | ∃ r ∈ w795744 g M, ∃ i < m, z = r * y ^ i}
  have hT : T ⊆ w666587 g M := by
    rintro _ ⟨r, hr, i, -, rfl⟩
    exact mul_mem (w545610 hr) (pow_mem hy i)
  have w742152 : ∀ z ∈ Submodule.span ℂ (w795744 g M : Set (w034115 g)), ∀ i < m,
      z * y ^ i ∈ Submodule.span ℂ T := by
    intro z hz i hi
    induction hz using Submodule.span_induction with
    | mem r hr => exact Submodule.subset_span ⟨r, hr, i, hi, rfl⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have hyT : y ^ m ∈ Submodule.span ℂ T := by
    rw [w295639.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at w000881
    rw [eq_neg_of_add_eq_zero_left w000881]
    refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact w742152 _ (w365541 _) i (Finset.mem_range.1 hi)
  have w275887 := w448893 hM hT (pow_mem hy m) hyT
  have hRA : ∀ r ∈ w795744 g M, r ∈ integralClosure (w795744 g M) (w034115 g) :=
    fun r hr => isIntegral_algebraMap (x := (⟨r, hr⟩ : w795744 g M))
  have w536121 : algebraMap ℂ (w034115 g) (w794249 M) ∈ integralClosure (w795744 g M) (w034115 g) := by
    have h := ((w548793 hM).isIntegral (by positivity)).map
      (algebraMap ℂ (w034115 g)).toIntAlgHom
    exact h.tower_top
  have hsum : ∀ z ∈ Submodule.span (IntermediateField.adjoin ℚ {w794249 M}) T,
      ∃ c : ℕ → w034115 g, (∀ i, c i ∈ integralClosure (w795744 g M) (w034115 g)) ∧
        z = ∑ i ∈ Finset.range m, c i * y ^ i := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, i, hi, rfl⟩ := hz
      refine ⟨fun j => if j = i then r else 0, fun j => ?_, ?_⟩
      · show (if j = i then r else 0) ∈ integralClosure (w795744 g M) (w034115 g)
        split_ifs
        · exact hRA r hr
        · exact zero_mem _
      · simp [Finset.mem_range.2 hi]
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨c', hc', rfl⟩ := hb
      exact ⟨c + c', fun i => add_mem (hc i) (hc' i), by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul k a _ ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      have hk : algebraMap ℂ (w034115 g) (k : ℂ) ∈ integralClosure (w795744 g M) (w034115 g) :=
        w916438 (S := (integralClosure (w795744 g M) (w034115 g)).restrictScalars ℚ) w536121
          (w104900 hM k)
      refine ⟨fun i => algebraMap ℂ (w034115 g) (k : ℂ) * c i, fun i => mul_mem hk (hc i), ?_⟩
      change algebraMap ℂ (w034115 g) (k : ℂ) * _ = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  obtain ⟨c, hc, w924030⟩ := hsum _ w275887
  exact w897482 c hc w924030

private theorem w954687 {M : ℕ} (hM : 0 < M) (hfin : Algebra.FiniteType ℂ (w544918 g M)) :
    ∃ G : Finset (w034115 g), (G : Set (w034115 g)) ⊆ w666587 g M ∧
      w666587 g M ≤ Algebra.adjoin ℚ (G : Set (w034115 g)) := by
  classical
  obtain ⟨t, ht⟩ := hfin.out
  have w477261 : ∀ a : w544918 g M, ∃ T : Finset (w034115 g), (T : Set (w034115 g)) ⊆ w666587 g M ∧
      (a : w034115 g) ∈ Submodule.span ℂ (T : Set (w034115 g)) := by
    intro a
    have ha : (a : w034115 g) ∈ Algebra.adjoin ℂ (w666587 g M : Set (w034115 g)) := a.2
    have w005232 : Submonoid.closure (w666587 g M : Set (w034115 g)) = (w666587 g M).toSubmonoid :=
      Submonoid.closure_eq (w666587 g M).toSubmonoid
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, w005232] at ha
    exact Submodule.mem_span_finite_of_mem_span ha
  choose T hT w553500 using w477261
  set S := t.biUnion T
  have hS : (S : Set (w034115 g)) ⊆ w666587 g M := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.1 hx
    exact hT a hxa
  have hCS : w544918 g M ≤ Algebra.adjoin ℂ (S : Set (w034115 g)) := by
    intro y hy
    have hy' : (⟨y, hy⟩ : w544918 g M) ∈ Algebra.adjoin ℂ (t : Set (w544918 g M)) :=
      ht ▸ Algebra.mem_top
    have w428092 : y ∈ (Algebra.adjoin ℂ (t : Set (w544918 g M))).map (w544918 g M).val :=
      Subalgebra.mem_map.2 ⟨_, hy', rfl⟩
    rw [AlgHom.map_adjoin] at w428092
    refine Algebra.adjoin_le ?_ w428092
    rintro _ ⟨a, ha, rfl⟩
    exact (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin ℂ (S : Set (w034115 g))))).2
      (fun x hx => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)) (w553500 a)
  set ζ := algebraMap ℂ (w034115 g) (w794249 M)
  refine ⟨insert ζ S, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset (w536690 M) hS
  have w088781 : Submonoid.closure (S : Set (w034115 g)) ≤
      (Algebra.adjoin ℚ ((insert ζ S : Finset (w034115 g)) : Set (w034115 g))).toSubmonoid :=
    Submonoid.closure_le.2 fun x hx => Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  have hζ : ζ ∈ Algebra.adjoin ℚ ((insert ζ S : Finset (w034115 g)) : Set (w034115 g)) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self ζ S))
  intro y hy
  have w567796 : y ∈ Algebra.adjoin ℂ (S : Set (w034115 g)) := hCS (Algebra.subset_adjoin hy)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at w567796
  obtain ⟨U, w455757, hyU⟩ := Submodule.mem_span_finite_of_mem_span w567796
  have w417225 : (U : Set (w034115 g)) ⊆ w666587 g M := fun x hx =>
    (Submonoid.closure_le.2 hS : Submonoid.closure (S : Set (w034115 g)) ≤ (w666587 g M).toSubmonoid) (w455757 hx)
  have w275887 := w448893 hM w417225 hy hyU
  clear hy w567796 hyU
  induction w275887 using Submodule.span_induction with
  | mem x hx => exact w088781 (w455757 hx)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul k x _ hx =>
    change algebraMap ℂ (w034115 g) (k : ℂ) * x ∈ _
    exact mul_mem (w916438 hζ (w104900 hM k)) hx

theorem w105779 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) : w399623 g M := by
  classical
  have w646646 : 0 < M := hL.v585129
  obtain ⟨N⟩ := w648893 hL
  have hν : ∀ y ∈ w544918 g M, ∃ ν : Polynomial (MvPolynomial (w594081 g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.v489398).toRingHom y ν = 0 := fun y hy => by
    obtain ⟨ν, δ, w295639, -, w000881, -⟩ := w841679.w128204 hL N y hy
    exact ⟨ν, w295639, w000881⟩
  obtain ⟨G, w967377, w889387⟩ := w954687 w646646 (w291004 hL)
  obtain ⟨s, hs⟩ := fg_adjoin_of_finite (R := w795744 g M) G.finite_toSet
    fun x hx => w978066 w646646 N hν (w967377 hx)
  refine ⟨s, ?_⟩
  rw [hs, Subalgebra.coe_toSubmodule]
  ext y
  constructor
  · intro hy
    have hsub : (G : Set (w034115 g)) ⊆
        ((Algebra.adjoin (w795744 g M) (G : Set (w034115 g))).restrictScalars ℚ : Set (w034115 g)) :=
      Algebra.subset_adjoin
    exact Algebra.adjoin_le hsub (w889387 hy)
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact w967377 hx
    | algebraMap r =>
      exact Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact w343485 M a) r.2
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb

theorem w917839 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    w399623 g M := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w105779 (w140021 M hM w646646 h4)⟩

end w439130.w611278

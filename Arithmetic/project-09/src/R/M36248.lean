import Mathlib
import R.M14291
import R.M67315
import R.M88175
import R.M49492
import R.M17710
import R.M27649

universe u

namespace w947660

noncomputable def w424033 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (w543347 k m) S] (J : Finset (Fin m)) : Ideal S :=
  Ideal.span (w721974 k m S '' (J : Set (Fin m)))

theorem w864231 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (w543347 k m) S] (J : Finset (Fin m)) :
    w424033 k m S J = Ideal.span (w721974 k m S '' (J : Set (Fin m))) :=
  rfl

theorem w256667 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (w543347 k m) S] (J : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ J) : w721974 k m S j ∈ w424033 k m S J :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

theorem w748253 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (w543347 k m) S] (J : Finset (Fin m)) (I : Ideal S)
    (hI : ∀ j ∈ J, w721974 k m S j ∈ I) : w424033 k m S J ≤ I := by
  refine Ideal.span_le.mpr ?_
  rintro x ⟨j, hj, rfl⟩
  exact hI j (Finset.mem_coe.mp hj)

theorem w589258 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (w543347 k m) S] (J : Finset (Fin m)) :
    Ideal.map (algebraMap (w543347 k m) S) (w234372 k m J) =
      w424033 k m S J := by
  rw [w864231, w128603, Ideal.map_span, Set.image_image]
  rfl

@[reducible] noncomputable def w880750 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (w543347 k m) S] (J : Finset (Fin m)) :
    Algebra (MvPolynomial (ULift.{u} (Fin (m - J.card))) k) (S ⧸ w424033 k m S J) :=
  RingHom.toAlgebra
    (((Ideal.Quotient.mk (w424033 k m S J)).comp
      (algebraMap (w543347 k m) S)).comp (w299130 k m J).toRingHom)

private theorem w721403 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S] :
    (algebraMap (w543347 k m) S).Etale := by
  have hiff : (algebraMap (w543347 k m) S).toAlgebra
      = (inferInstance : Algebra (w543347 k m) S) :=
    Algebra.algebra_ext _ _ fun r => rfl
  show @Algebra.Etale _ _ _ _ (algebraMap (w543347 k m) S).toAlgebra
  rw [hiff]
  infer_instance

theorem w484496 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (w543347 k m) S]
    [Algebra.Etale (w543347 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (w513829 : ∀ j ∈ J, w721974 k m S j ∈ q) :
    IsRegularLocalRing
      (A ⧸ Ideal.map (algebraMap S A) (w424033 k m S J)) := by
  classical
  have hIq : w424033 k m S J ≤ q := w748253 k m S J q w513829
  have hq' : (Ideal.map (Ideal.Quotient.mk (w424033 k m S J)) q).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hIq)
  let w753140 : Algebra (w543347 k (m - J.card)) (S ⧸ w424033 k m S J) :=
    w880750 k m S J
  have : Algebra.Etale (w543347 k (m - J.card)) (S ⧸ w424033 k m S J) :=
    w003769 k m J (algebraMap (w543347 k m) S)
      (w721403 k m S) (w424033 k m S J)
      (w589258 k m S J).symm
  have h2 : Submonoid.map (Ideal.Quotient.mk (w424033 k m S J)) q.primeCompl
      = (Ideal.map (Ideal.Quotient.mk (w424033 k m S J)) q).primeCompl := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨b, hb, hba⟩ hcon
      refine hb ((Ideal.mem_quotient_iff_mem hIq).mp ?_)
      rw [hba]
      exact hcon
    · intro ha
      exact ⟨a, fun hq => ha ((Ideal.mem_quotient_iff_mem hIq).mpr hq), rfl⟩
  have hloc : IsLocalization
      (Submonoid.map (Ideal.Quotient.mk (w424033 k m S J)) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (w424033 k m S J)) :=
    inferInstanceAs (IsLocalization
      (Algebra.algebraMapSubmonoid (S ⧸ w424033 k m S J) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (w424033 k m S J)))
  have : IsLocalization (Ideal.map (Ideal.Quotient.mk (w424033 k m S J)) q).primeCompl
      (A ⧸ Ideal.map (algebraMap S A) (w424033 k m S J)) := h2 ▸ hloc
  exact w550799 k (m - J.card)
    (S ⧸ w424033 k m S J)
    (Ideal.map (Ideal.Quotient.mk (w424033 k m S J)) q)
    (A ⧸ Ideal.map (algebraMap S A) (w424033 k m S J))

private theorem w038002 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J' : Finset (Fin m))
    (hJ' : ∀ i ∈ J', w721974 k m S i ∈ q) (j : Fin m) (hj : j ∉ J') :
    algebraMap S A (w721974 k m S j) ∉
      IsLocalRing.maximalIdeal A ^ 2 ⊔ Ideal.map (algebraMap S A) (w424033 k m S J') := by
  classical
  let w416139 : Algebra k S := ((algebraMap (w543347 k m) S).comp
    (algebraMap k (w543347 k m))).toAlgebra
  have : IsScalarTower k (w543347 k m) S := IsScalarTower.of_algebraMap_eq' rfl
  let w546546 : Algebra k A := ((algebraMap S A).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq' rfl
  let D : Derivation k S S :=
    w165449.w175951 k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  let w231127 : Derivation k A A := D.v744728 q.primeCompl
  have hDA : ∀ s : S, w231127 (algebraMap S A s) = algebraMap S A (D s) :=
    Derivation.w017332 D q.primeCompl
  have w252782 : D (w721974 k m S j) = 1 :=
    w165449.w486789 k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  have w564942 : ∀ i : Fin m, i ≠ j → D (w721974 k m S i) = 0 := by
    intro i w713276
    have w974735 : (ULift.up.{u} j) ≠ ULift.up.{u} i := fun h => w713276 (congrArg ULift.down h).symm
    exact w165449.w484034 k (ULift.{u} (Fin m)) S
      (ULift.up.{u} j) (ULift.up.{u} i) w974735
  have w909957 : Ideal.map (algebraMap S A) (w424033 k m S J')
      = Ideal.span ((fun i : Fin m => algebraMap S A (w721974 k m S i)) ''
        (J' : Set (Fin m))) := by
    rw [w864231, Ideal.map_span, Set.image_image]
  have w612143 : Ideal.span ((fun i : Fin m => algebraMap S A (w721974 k m S i)) ''
      (J' : Set (Fin m))) ≤ IsLocalRing.maximalIdeal A := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨i, hi, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (w721974 k m S i)
      inferInstance).mpr (hJ' i (Finset.mem_coe.mp hi))
  intro hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  have hsq : IsLocalRing.maximalIdeal A ^ 2
      = IsLocalRing.maximalIdeal A * IsLocalRing.maximalIdeal A := sq _
  rw [hsq] at ha
  have w838079 : w231127 a ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro p hp r hr
      rw [w231127.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hr)
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
  rw [w909957] at hb
  have w826361 : w231127 b ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro z ⟨i, hi, rfl⟩
      rw [hDA, w564942 i (by rintro rfl; exact hj (Finset.mem_coe.mp hi)), map_zero]
      exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro x y hx hy w322294 w978985
      rw [map_add]
      exact add_mem w322294 w978985
    · intro c x hx w322294
      have hxm : x ∈ IsLocalRing.maximalIdeal A := w612143 hx
      rw [smul_eq_mul, w231127.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ w322294) (Ideal.mul_mem_right _ _ hxm)
  have w313712 : w231127 (algebraMap S A (w721974 k m S j)) = 1 := by
    rw [hDA, w252782, map_one]
  rw [← hab, map_add] at w313712
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [← w313712]
    exact add_mem w838079 w826361
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem w922121 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (w543347 k m) S]
    [Algebra.Etale (w543347 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (w513829 : ∀ j ∈ J, w721974 k m S j ∈ q) :
    ringKrullDim (A ⧸ Ideal.map (algebraMap S A) (w424033 k m S J)) +
        (J.card : WithBot ℕ∞) = ringKrullDim A := by
  classical
  have : IsRegularLocalRing A := w550799 k m S q A
  revert w513829
  induction J using Finset.induction_on with
  | empty =>
      intro _
      have h0 : Ideal.map (algebraMap S A) (w424033 k m S (∅ : Finset (Fin m))) = ⊥ := by
        rw [w864231]
        simp
      have w441061 : (⊥ : Ideal A) = RingHom.ker (RingHom.id A) := by
        ext a
        simp [RingHom.mem_ker]
      have e : (A ⧸ (⊥ : Ideal A)) ≃+* A :=
        (Ideal.quotEquivOfEq w441061).trans
          (RingHom.quotientKerEquivOfSurjective
            (show Function.Surjective (RingHom.id A) from fun a => ⟨a, rfl⟩))
      rw [h0, ringKrullDim_eq_of_ringEquiv e]
      simp
  | @insert j J' w138800 ih =>
      intro w513829
      have hJ' : ∀ i ∈ J', w721974 k m S i ∈ q := fun i hi =>
        w513829 i (Finset.mem_insert_of_mem hi)
      have w602861 : w721974 k m S j ∈ q := w513829 j (Finset.mem_insert_self _ _)
      set I' := Ideal.map (algebraMap S A) (w424033 k m S J') with hI'
      have hR : IsRegularLocalRing (A ⧸ I') :=
        w484496 k m S q A J' hJ'
      set y : A := algebraMap S A (w721974 k m S j) with hy
      have w627888 : Ideal.map (algebraMap S A) (w424033 k m S (insert j J'))
          = I' ⊔ Ideal.span {y} := by
        rw [hI', hy, w864231, w864231, Finset.coe_insert,
          Set.image_insert_eq, Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
          Set.image_singleton]
        exact sup_comm _ _
      have w477261 : Ideal.map (Ideal.Quotient.mk I') (Ideal.span {y})
          = Ideal.span {Ideal.Quotient.mk I' y} := by
        rw [Ideal.map_span, Set.image_singleton]
      have e := (Ideal.quotEquivOfEq w477261.symm).trans
        (DoubleQuot.quotQuotEquivQuotSup I' (Ideal.span {y}))
      have w748647 : ringKrullDim
          (A ⧸ Ideal.map (algebraMap S A) (w424033 k m S (insert j J')))
          = ringKrullDim ((A ⧸ I') ⧸ Ideal.span {Ideal.Quotient.mk I' y}) := by
        rw [w627888]
        exact (ringKrullDim_eq_of_ringEquiv e).symm
      have w093846 : IsLocalRing.maximalIdeal (A ⧸ I')
          = Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A) :=
        (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I')
          Ideal.Quotient.mk_surjective).symm
      have hy1 : Ideal.Quotient.mk I' y ∈ IsLocalRing.maximalIdeal (A ⧸ I') := by
        rw [w093846, hy]
        exact Ideal.mem_map_of_mem _
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff A q (w721974 k m S j)
            inferInstance).mpr w602861)
      have hy2 : Ideal.Quotient.mk I' y ∉ IsLocalRing.maximalIdeal (A ⧸ I') ^ 2 := by
        rw [w093846, ← Ideal.map_pow]
        intro hcon
        have w606127 : y ∈ Ideal.comap (Ideal.Quotient.mk I')
            (Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A ^ 2)) := hcon
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at w606127
        rw [hy, hI'] at w606127
        exact w038002 k m S q A J' hJ' j w138800 w606127
      have w424931 :=
        IsRegularLocalRing.w183989 hy1 hy2
      rw [w748647, Finset.card_insert_of_notMem w138800]
      have hcard : (((J'.card + 1 : ℕ)) : WithBot ℕ∞) = 1 + (J'.card : WithBot ℕ∞) := by
        push_cast
        ring
      rw [hcard, ← add_assoc, w424931]
      exact ih hJ'

private theorem w164239 (Q : Type u) [CommRing Q] [IsRegularLocalRing Q] :
    ∃ (n : ℕ) (z : Fin n → Q), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal Q ∧
      (n : WithBot ℕ∞) = ringKrullDim Q := by
  classical
  have : IsLocalRing Q := inferInstance
  have : IsNoetherianRing Q := inferInstance
  have : Module.Finite (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) :=
    inferInstance
  have w390671 : Function.Surjective (algebraMap Q (IsLocalRing.ResidueField Q)) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y, rfl⟩
  set b := Module.finBasis (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) with hb
  have hsurj : Function.Surjective (IsLocalRing.maximalIdeal Q).toCotangent :=
    Ideal.toCotangent_surjective _
  choose w hw using fun i => hsurj (b i)
  have w330226 : Submodule.span Q (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span (IsLocalRing.ResidueField Q) (Set.range b) := by
      rw [b.span_eq]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span hy
    · exact zero_mem _
    · intro y z _ _ hy hz
      exact add_mem hy hz
    · intro c y _ hy
      obtain ⟨c', rfl⟩ := w390671 c
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hy
  have w102701 : ⇑(IsLocalRing.maximalIdeal Q).toCotangent '' (Set.range w) = Set.range b := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hw)
  have w019661 : Submodule.span Q (Set.range w) = ⊤ := by
    refine IsLocalRing.CotangentSpace.map_eq_top_iff.mp ?_
    rw [Submodule.map_span, w102701]
    exact w330226
  refine ⟨Module.finrank (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q),
    fun i => ((w i : Q)), ?_, ?_⟩
  · have h1 : Submodule.map (IsLocalRing.maximalIdeal Q).subtype
        (Submodule.span Q (Set.range w)) = Ideal.span (Set.range fun i => ((w i : Q))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← h1, w019661, Submodule.map_subtype_top]
  · exact (IsRegularLocalRing.iff_finrank_cotangentSpace Q).mp ‹_›

theorem w812600 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (w543347 k m) S]
    [Algebra.Etale (w543347 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, w721974 k m S j ∈ q) :
    ∃ (d : ℕ) (x : Fin d → S),
      (∀ i, x i ∈ q) ∧
      (∀ j ∈ J₀, ∃ i, x i = w721974 k m S j) ∧
      Ideal.span (Set.range fun i => algebraMap S A (x i)) = IsLocalRing.maximalIdeal A ∧
      (d : WithBot ℕ∞) = ringKrullDim A := by
  classical
  set I := Ideal.map (algebraMap S A) (w424033 k m S J₀) with w414730
  have hreg : IsRegularLocalRing (A ⧸ I) :=
    w484496 k m S q A J₀ hJ₀
  have : IsLocalRing (A ⧸ I) := inferInstance
  obtain ⟨n, z, w944070, w706919⟩ := w164239 (A ⧸ I)
  have w525960 : I ≤ IsLocalRing.maximalIdeal A := by
    rw [w414730]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro s hs
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q s inferInstance).mpr
      (w748253 k m S J₀ q hJ₀ hs)
  have w060133 : IsLocalRing.maximalIdeal (A ⧸ I)
      = Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal A) :=
    (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).symm
  choose a ha using fun i : Fin n => Ideal.Quotient.mk_surjective (z i)
  have w645884 : ∀ i, a i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    refine (Ideal.mem_quotient_iff_mem w525960).mp ?_
    rw [← w060133, ha i, ← w944070]
    exact Ideal.subset_span ⟨i, rfl⟩
  choose w022064 w098450 using fun i : Fin n => IsLocalization.surj (M := q.primeCompl) (a i)
  have hsq : ∀ i : Fin n, (w022064 i).1 ∈ q := by
    intro i
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (w022064 i).1 inferInstance).mp ?_
    rw [← w098450 i]
    exact Ideal.mul_mem_right _ _ (w645884 i)
  refine ⟨J₀.card + n,
    Fin.append
      (fun i : Fin J₀.card => w721974 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
      (fun i : Fin n => (w022064 i).1), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hJ₀ _ (J₀.equivFin.symm i).2
    · rw [Fin.append_right]
      exact hsq i
  · intro j hj
    refine ⟨Fin.castAdd n (J₀.equivFin ⟨j, hj⟩), ?_⟩
    rw [Fin.append_left, Equiv.symm_apply_apply]
  · have hxq : ∀ i : Fin (J₀.card + n),
        Fin.append
          (fun i : Fin J₀.card =>
            w721974 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (w022064 i).1) i ∈ q := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hJ₀ _ (J₀.equivFin.symm i).2
      · rw [Fin.append_right]
        exact hsq i
    have w438916 : Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            w721974 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (w022064 i).1) i)) ≤ IsLocalRing.maximalIdeal A := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _ inferInstance).mpr (hxq i)
    have w153368 : I ≤ Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            w721974 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (w022064 i).1) i)) := by
      rw [w414730, w864231, Ideal.map_span, Set.image_image]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      refine Ideal.subset_span ⟨Fin.castAdd n (J₀.equivFin ⟨j, Finset.mem_coe.mp hj⟩), ?_⟩
      refine congrArg (algebraMap S A) ?_
      rw [Fin.append_left, Equiv.symm_apply_apply]
    refine le_antisymm w438916 ?_
    intro y hy
    refine (Ideal.mem_quotient_iff_mem w153368).mp ?_
    have hz : ∀ i : Fin n, z i ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            w721974 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (w022064 i).1) i))) := by
      intro i
      have hunit : IsUnit (Ideal.Quotient.mk I (algebraMap S A ((w022064 i).2 : S))) :=
        (IsLocalization.map_units A ((w022064 i).2)).map (Ideal.Quotient.mk I)
      obtain ⟨v, w573381⟩ := isUnit_iff_exists_inv.mp hunit
      have hmem : Ideal.Quotient.mk I (algebraMap S A ((w022064 i).1))
          ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
            algebraMap S A (Fin.append
              (fun i : Fin J₀.card =>
                w721974 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
              (fun i : Fin n => (w022064 i).1) i))) := by
        refine Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Fin.natAdd J₀.card i, ?_⟩)
        exact congrArg (algebraMap S A) (Fin.append_right _ _ i)
      have heq : Ideal.Quotient.mk I (algebraMap S A ((w022064 i).1))
          = z i * Ideal.Quotient.mk I (algebraMap S A ((w022064 i).2 : S)) := by
        rw [← w098450 i, map_mul, ha i]
      have hzi : z i = Ideal.Quotient.mk I (algebraMap S A ((w022064 i).1)) * v := by
        rw [heq, mul_assoc, w573381, mul_one]
      rw [hzi]
      exact Ideal.mul_mem_right _ _ hmem
    have w125084 : IsLocalRing.maximalIdeal (A ⧸ I) ≤ Ideal.map (Ideal.Quotient.mk I)
        (Ideal.span (Set.range fun i =>
          algebraMap S A (Fin.append
            (fun i : Fin J₀.card =>
              w721974 k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
            (fun i : Fin n => (w022064 i).1) i))) := by
      rw [← w944070]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hz i
    refine w125084 ?_
    rw [w060133]
    exact Ideal.mem_map_of_mem _ hy
  · have h2 := w922121 k m S q A J₀ hJ₀
    rw [← w414730] at h2
    rw [← h2, ← w706919, Nat.cast_add]
    exact add_comm _ _

end w947660

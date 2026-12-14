import Mathlib
import R.M36248
import R.M14291
import R.M17710
import R.M27649

universe u

namespace w947660

private theorem w508176 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S]
    [Nontrivial S] : Function.Injective (algebraMap (w543347 k m) S) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra h
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
    (mem_nonZeroDivisors_of_ne_zero h)
  have h1 : (1 : S) = 0 := by
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [smul_zero, Algebra.smul_def, ha, zero_mul]
  exact one_ne_zero h1

private theorem w601975 {S : Type u} [CommRing S] (a : S)
    (h : ∀ (Q : Ideal S) [Q.IsPrime],
      (Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S))).IsRadical) :
    (Ideal.span ({a} : Set S)).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  by_contra hxI
  obtain ⟨K, w298820⟩ : ∃ K : Ideal S, ∀ b : S, b ∈ K ↔ b * x ∈ Ideal.span ({a} : Set S) :=
    ⟨{ carrier := {s : S | s * x ∈ Ideal.span ({a} : Set S)}
       zero_mem' := by
         show (0 : S) * x ∈ Ideal.span ({a} : Set S)
         rw [zero_mul]
         exact Ideal.zero_mem _
       add_mem' := by
         intro b c hb hc
         show (b + c) * x ∈ Ideal.span ({a} : Set S)
         rw [add_mul]
         exact Ideal.add_mem _ hb hc
       smul_mem' := by
         intro c b hb
         show (c • b) * x ∈ Ideal.span ({a} : Set S)
         rw [smul_eq_mul, mul_assoc]
         exact Ideal.mul_mem_left _ c hb },
     fun b => Iff.rfl⟩
  have w068509 : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ K := by rw [htop]; exact Submodule.mem_top
    have h2 := (w298820 1).mp h1
    rw [one_mul] at h2
    exact hxI h2
  obtain ⟨Q, w703124, w552198⟩ := Ideal.exists_le_maximal K w068509
  have hQp : Q.IsPrime := w703124.isPrime
  have w062432 := h Q
  have w462571 : (algebraMap S (Localization.AtPrime Q) x) ^ n ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) := by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hn
  have w940419 : algebraMap S (Localization.AtPrime Q) x ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) :=
    w062432 (Ideal.mem_radical_iff.mpr ⟨n, w462571⟩)
  rw [Ideal.map_span, Set.image_singleton] at w940419
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp w940419
  obtain ⟨⟨y, s⟩, w336925⟩ := IsLocalization.surj (M := Q.primeCompl) c
  have key : algebraMap S (Localization.AtPrime Q) (x * (s : S)) =
      algebraMap S (Localization.AtPrime Q) (a * y) := by
    have h1 : algebraMap S (Localization.AtPrime Q) (x * (s : S))
        = (c * algebraMap S (Localization.AtPrime Q) (s : S)) *
            algebraMap S (Localization.AtPrime Q) a := by
      rw [map_mul, ← hc]; ring
    rw [h1, w336925, map_mul]; ring
  obtain ⟨w396367, hd⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp key
  have w992234 : ((w396367 : S) * (s : S)) * x ∈ Ideal.span ({a} : Set S) := by
    have heq : ((w396367 : S) * (s : S)) * x = (w396367 : S) * (x * (s : S)) := by ring
    rw [heq, hd]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self a))
  have hmem : ((w396367 : S) * (s : S)) ∈ K := (w298820 _).mpr w992234
  have w996371 : ((w396367 : S) * (s : S)) ∈ Q := w552198 hmem
  rcases hQp.mem_or_mem w996371 with w869464 | w869464
  · exact w396367.2 w869464
  · exact s.2 w869464

theorem w651881 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S]
    [Nontrivial S] : Function.Injective (w721974 k m S) := by
  have hinj := w508176 k m S
  intro i j hij
  have h : (MvPolynomial.X (ULift.up i) : w543347 k m)
      = MvPolynomial.X (ULift.up j) := by
    apply hinj
    rw [← w588875, ← w588875]
    exact hij
  exact congrArg ULift.down (MvPolynomial.X_injective h)

theorem w743373 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (w513829 : ∀ j ∈ J, w721974 k m S j ∈ q)
    (w817069 : ∀ j ∈ J, algebraMap S A (w721974 k m S j) ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun j : { x : Fin m // x ∈ J } =>
          (IsLocalRing.maximalIdeal A).toCotangent
            ⟨algebraMap S A (w721974 k m S (j : Fin m)), w817069 (j : Fin m) j.2⟩ :
        { x : Fin m // x ∈ J } → IsLocalRing.CotangentSpace A) := by
  classical
  have hreg : IsRegularLocalRing A := w550799 k m S q A
  have hnt : Nontrivial S := by
    rcases subsingleton_or_nontrivial S with hs | hs
    · exfalso
      have := hs
      have w754179 : (1 : S) = (0 : S) := Subsingleton.elim _ _
      have hA : (1 : A) = 0 := by
        calc (1 : A) = algebraMap S A 1 := (map_one _).symm
          _ = algebraMap S A 0 := by rw [w754179]
          _ = 0 := map_zero _
      exact one_ne_zero hA
    · exact hs
  obtain ⟨d, w, hwq, w976717, w477261, hdim⟩ :=
    w812600 k m S q A J w513829
  have w554065 : ∀ i, algebraMap S A (w i) ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← w477261]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin d → IsLocalRing.CotangentSpace A,
      ∀ i, y i = (IsLocalRing.maximalIdeal A).toCotangent ⟨algebraMap S A (w i), w554065 i⟩ :=
    ⟨_, fun i => rfl⟩
  have key : ∀ (b : A), b ∈ Ideal.span (Set.range fun i => algebraMap S A (w i)) →
      ∀ (hb : b ∈ IsLocalRing.maximalIdeal A),
        (IsLocalRing.maximalIdeal A).toCotangent ⟨b, hb⟩ ∈
          Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro b w055743
    have hb' : b ∈ Submodule.span A (Set.range fun i => algebraMap S A (w i)) := w055743
    clear w055743
    induction hb' using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        intro hz'
        exact Submodule.subset_span ⟨i, by rw [hy i]⟩
    | zero =>
        intro hz'
        have h0 : (⟨(0 : A), hz'⟩ : IsLocalRing.maximalIdeal A) = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add z z' hz hz' ihz w775196 =>
        intro w917417
        have w172296 : z ∈ IsLocalRing.maximalIdeal A := by rw [← w477261]; exact hz
        have w057127 : z' ∈ IsLocalRing.maximalIdeal A := by rw [← w477261]; exact hz'
        have hsum : (⟨z + z', w917417⟩ : IsLocalRing.maximalIdeal A) = ⟨z, w172296⟩ + ⟨z', w057127⟩ := rfl
        rw [hsum, map_add]
        exact Submodule.add_mem _ (ihz w172296) (w775196 w057127)
    | smul c z hz ih =>
        intro w917417
        have w172296 : z ∈ IsLocalRing.maximalIdeal A := by rw [← w477261]; exact hz
        have w387345 : (⟨c • z, w917417⟩ : IsLocalRing.maximalIdeal A) = c • ⟨z, w172296⟩ := rfl
        rw [w387345, map_smul, ← IsScalarTower.algebraMap_smul (IsLocalRing.ResidueField A) c]
        exact Submodule.smul_mem _ _ (ih w172296)
  have w212145 : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro v _
    obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective (IsLocalRing.maximalIdeal A) v
    exact key b (by rw [w477261]; exact hb) hb
  have hcard0 : ((d : ℕ) : WithBot ℕ∞) =
      ((Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) : ℕ) :
        WithBot ℕ∞) :=
    hdim.trans ((IsRegularLocalRing.iff_finrank_cotangentSpace A).mp ‹_›).symm
  have hcard : Fintype.card (Fin d) =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) := by
    rw [Fintype.card_fin]
    exact_mod_cast hcard0
  have w599834 : LinearIndependent (IsLocalRing.ResidueField A) y :=
    linearIndependent_of_top_le_span_of_card_eq_finrank w212145 hcard
  have w779278 : ∀ j : { x : Fin m // x ∈ J },
      ∃ i : Fin d, w i = w721974 k m S (j : Fin m) := fun j => w976717 (j : Fin m) j.2
  choose f hf using w779278
  have hfinj : Function.Injective f := by
    intro j₁ j₂ w610183
    have h1 : w721974 k m S (j₁ : Fin m) = w721974 k m S (j₂ : Fin m) := by
      rw [← hf j₁, ← hf j₂, w610183]
    exact Subtype.ext (w651881 k m S h1)
  have hcomp := w599834.comp f hfinj
  have heq : y ∘ f = fun j : { x : Fin m // x ∈ J } =>
      (IsLocalRing.maximalIdeal A).toCotangent
        ⟨algebraMap S A (w721974 k m S (j : Fin m)), w817069 (j : Fin m) j.2⟩ := by
    funext j
    have h1 : (⟨algebraMap S A (w (f j)), w554065 (f j)⟩ : IsLocalRing.maximalIdeal A)
        = ⟨algebraMap S A (w721974 k m S (j : Fin m)), w817069 (j : Fin m) j.2⟩ :=
      Subtype.ext (congrArg (algebraMap S A) (hf j))
    show y (f j) = _
    rw [hy (f j)]
    exact congrArg _ h1
  rw [← heq]
  exact hcomp

theorem w411810 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (w543347 k m) S]
    [Algebra.Etale (w543347 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (w513829 : ∀ j ∈ J, w721974 k m S j ∈ q) :
    (Ideal.span ({∏ j ∈ J, algebraMap S A (w721974 k m S j)} : Set A)).IsRadical := by
  classical
  have hreg : IsRegularLocalRing A := w550799 k m S q A
  have w817069 : ∀ j ∈ J, algebraMap S A (w721974 k m S j) ∈ IsLocalRing.maximalIdeal A := by
    intro j hj
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q
      (w721974 k m S j)).mpr (w513829 j hj)
  have hli := w743373 k m S q A J w513829 w817069
  have w137697 := _root_.IsRegularLocalRing.w978135
    (fun j : { x : Fin m // x ∈ J } => algebraMap S A (w721974 k m S (j : Fin m)))
    (fun j => w817069 (j : Fin m) j.2) hli
  rw [← Finset.prod_coe_sort J (fun j => algebraMap S A (w721974 k m S j))]
  exact w137697

theorem w925488 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (w543347 k m) S]
    [Algebra.Etale (w543347 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (T : Finset (Fin m)) :
    (Ideal.map (algebraMap S A)
      (Ideal.span ({∏ j ∈ T, w721974 k m S j} : Set S))).IsRadical := by
  classical
  obtain ⟨J, w094489⟩ : ∃ J : Finset (Fin m),
      J = T.filter (fun j => w721974 k m S j ∈ q) := ⟨_, rfl⟩
  have w023720 : J ⊆ T := by rw [w094489]; exact Finset.filter_subset _ _
  have w513829 : ∀ j ∈ J, w721974 k m S j ∈ q := by
    intro j hj
    rw [w094489] at hj
    exact (Finset.mem_filter.mp hj).2
  have hunit : IsUnit (∏ j ∈ T \ J, algebraMap S A (w721974 k m S j)) := by
    refine Finset.prod_induction _ _ (fun u v hu w573381 => hu.mul w573381) isUnit_one ?_
    intro j hj
    have h1 := Finset.mem_sdiff.mp hj
    have hj' : w721974 k m S j ∉ q := by
      intro hmem
      exact h1.2 (by rw [w094489]; exact Finset.mem_filter.mpr ⟨h1.1, hmem⟩)
    exact IsLocalization.map_units A (⟨w721974 k m S j, hj'⟩ : q.primeCompl)
  have hsplit : ∏ j ∈ T, algebraMap S A (w721974 k m S j)
      = (∏ j ∈ T \ J, algebraMap S A (w721974 k m S j)) *
        ∏ j ∈ J, algebraMap S A (w721974 k m S j) := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset w023720]
  rw [Ideal.map_span, Set.image_singleton, map_prod, hsplit,
    Ideal.span_singleton_mul_left_unit hunit _]
  exact w411810 k m S q A J w513829

theorem w667574 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (w543347 k m) S] [Algebra.Etale (w543347 k m) S]
    (T : Finset (Fin m)) :
    (Ideal.span ({∏ j ∈ T, w721974 k m S j} : Set S)).IsRadical := by
  refine w601975 (∏ j ∈ T, w721974 k m S j) ?_
  intro Q hQ
  have : Q.IsPrime := hQ
  exact w925488 k m S Q (Localization.AtPrime Q) T

theorem w184144 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (w543347 k m) S]
    [Algebra.Etale (w543347 k m) S] (T : Finset (Fin m)) :
    IsReduced (S ⧸ Ideal.span ({∏ j ∈ T, w721974 k m S j} : Set S)) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (w667574 k m S T)

end w947660

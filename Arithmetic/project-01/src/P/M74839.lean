module

public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w439130.w611278.Dual Set IntermediateField AlgebraicIndependent

namespace w082013

section Matroid

variable {α : Type*} {M : Matroid α}

theorem w120910 {S X Z : Set α} (hS : S.Finite) (hX : X.Finite) (w512847 : M.Indep Z)
    (w687020 : Z ⊆ M.closure (S ∪ X)) (hle : S.encard + X.encard ≤ Z.encard) :
    M.Indep (S ∪ X) ∧ Disjoint S X := by
  have hrk : Z.encard ≤ M.eRk (S ∪ X) := by
    rw [← M.eRk_closure_eq]
    exact w512847.encard_le_eRk_of_subset w687020
  have hsum : S.encard + X.encard ≤ (S ∪ X).encard :=
    hle.trans (hrk.trans (M.eRk_le_encard _))
  refine ⟨(M.indep_iff_eRk_eq_encard_of_finite (hS.union hX)).mpr
    (le_antisymm (M.eRk_le_encard _) ((encard_union_le S X).trans (hle.trans hrk))), ?_⟩
  have hfin : (S ∪ X).encard ≠ ⊤ := (hS.union hX).encard_lt_top.ne
  have w133056 : (S ∪ X).encard + (S ∩ X).encard ≤ (S ∪ X).encard + 0 := by
    rw [encard_union_add_encard_inter, add_zero]
    exact hsum
  rw [disjoint_iff_inter_eq_empty, ← encard_eq_zero]
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_left hfin).mp w133056)

theorem w039615 {S U T : Set α} (hU : U.Finite) (hT : T.Finite)
    (hUT : M.Indep (U ∪ T)) (hd : Disjoint U T) (hS : M.Indep S) (hSU : S ⊆ M.closure U) :
    M.Indep (S ∪ T) ∧ Disjoint S T ∧ S.Finite := by
  have w969483 : M.Indep U := hUT.subset subset_union_left
  obtain ⟨J, w513829, w159584⟩ :=
    hS.subset_isBasis_of_subset subset_union_left (union_subset hS.subset_ground w969483.subset_ground)
  have w073787 : J.encard ≤ U.encard := by
    rw [w513829.encard_eq_eRk, ← w969483.eRk_eq_encard, ← M.eRk_closure_eq U]
    exact M.eRk_mono (union_subset hSU (M.subset_closure U w969483.subset_ground))
  have w621630 : J.Finite := encard_lt_top_iff.mp (w073787.trans_lt hU.encard_lt_top)
  have w756927 : T ⊆ M.E := (hUT.subset subset_union_right).subset_ground
  have w477261 : U ∪ T ⊆ M.closure (J ∪ T) := union_subset
    ((w513829.subset_closure.trans (M.closure_mono subset_union_left)).trans' subset_union_right)
    ((M.subset_closure (J ∪ T) (union_subset w513829.indep.subset_ground w756927)).trans'
      subset_union_right)
  obtain ⟨hind, hdis⟩ := w120910 w621630 hT hUT w477261
    (by rw [encard_union_eq hd]; exact add_le_add_left w073787 _)
  exact ⟨hind.subset (union_subset_union_left T w159584), hdis.mono_left w159584, w621630.subset w159584⟩

end Matroid

variable [Algebra w687479 ℂ]

theorem v983919 (s : Set ℂ) : s ⊆ (matroid w687479 ℂ).E := by
  rw [matroid_e]
  exact subset_univ s

theorem v816072 {s : Set ℂ} {y : ℂ} :
    y ∈ (matroid w687479 ℂ).closure s ↔ IsAlgebraic (IntermediateField.adjoin w687479 s) y := by
  rw [matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  rfl

theorem w329975 {B : IntermediateField w687479 ℂ} {S X : Set ℂ} (hSB : S ⊆ B)
    (hBS : ∀ b ∈ B, b ∈ (matroid w687479 ℂ).closure S) (h : (matroid w687479 ℂ).Indep (S ∪ X))
    (hd : Disjoint S X) : AlgebraicIndependent B ((↑) : X → ℂ) := by
  have hsum : AlgebraicIndependent w687479 (Sum.elim ((↑) : X → ℂ) ((↑) : S → ℂ)) := by
    have hinj : Function.Injective (Sum.elim (inclusion (subset_union_right : X ⊆ S ∪ X))
        (inclusion (subset_union_left : S ⊆ S ∪ X))) :=
      (Set.inclusion_injective _).sumElim (Set.inclusion_injective _)
        fun a b hab => hd.ne_of_mem b.2 a.2 (congrArg Subtype.val hab).symm
    have := (matroid_indep_iff.mp h).comp _ hinj
    convert this using 1
    ext (_ | _) <;> rfl
  have hadj := (AlgebraicIndependent.sumElim_iff.mp hsum).2
  rw [Subtype.range_coe] at hadj
  have hle : Algebra.adjoin w687479 S ≤ B.toSubalgebra := Algebra.adjoin_le hSB
  let : Algebra (Algebra.adjoin w687479 S) B := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin w687479 S) B ℂ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin w687479 S) B := ⟨fun b => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin w687479 S) B ℂ)
      Subtype.val_injective]
    have hb := hBS b b.2
    rw [matroid_closure_eq] at hb
    exact hb⟩
  exact hadj.extendScalars B

end w082013

open w082013 in
public theorem w465113 : w727860 := by
  intro _ I J _ _ u t B hut
  have hinj := hut.injective
  have hu : Function.Injective u := hinj.comp Sum.inl_injective
  have ht : Function.Injective t := hinj.comp Sum.inr_injective
  have hUT : (matroid w687479 ℂ).Indep (range u ∪ range t) := by
    rw [← Sum.elim_range]
    exact hut.to_subtype_range
  have hd : Disjoint (range u) (range t) := by
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (hinj (hj.symm : Sum.elim u t (.inl i) = Sum.elim u t (.inr j)))
  obtain ⟨S, hS⟩ := (matroid w687479 ℂ).exists_isBasis (B : Set ℂ) (v983919 _)
  have hSB : S ⊆ B := hS.subset
  have hBS : ∀ b ∈ B, b ∈ (matroid w687479 ℂ).closure S := fun b hb => hS.subset_closure hb
  refine ⟨fun w955620 J' x hx hxt => ?_, fun hB w767786 => ?_⟩
  · have hSU : S ⊆ (matroid w687479 ℂ).closure (range u) := fun s hs =>
      v816072.mpr (w955620 s (hSB hs))
    obtain ⟨w238814, hST, w704948⟩ :=
      w039615 (finite_range u) (finite_range t) hUT hd hS.indep hSU
    have w029736 : range x ⊆ (matroid w687479 ℂ).closure (range t) := by
      rintro _ ⟨j, rfl⟩
      exact v816072.mpr (hxt j)
    obtain ⟨w356625, w308281, -⟩ := w039615 (finite_range t) w704948
      (by rwa [union_comm]) hST.symm hx.to_subtype_range w029736
    exact (algebraicIndependent_subtype_range hx.injective).mp
      (w329975 hSB hBS (union_comm S _ ▸ w356625) w308281.symm)
  · have w279961 : S.encard ≤ Fintype.card I := by
      by_contra hlt
      have hle : ((Fintype.card (Option I) : ℕ) : ℕ∞) ≤ S.encard := by
        rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt (not_le.mp hlt)
      obtain ⟨s, hsS, hs⟩ := exists_subset_encard_eq hle
      have hsfin : s.Finite := finite_of_encard_eq_coe hs
      have : Finite s := hsfin.to_subtype
      have hcard : Nat.card (Option I) = Nat.card s := by
        rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact_mod_cast (hs ▸ hsfin.cast_ncard_eq).symm
      obtain ⟨e⟩ := Finite.card_eq.mp hcard
      exact hB (fun o => ⟨e o, hSB (hsS (e o).2)⟩) (AlgebraicIndependent.of_comp B.val
        ((matroid_indep_iff.mp (hS.indep.subset hsS)).comp e e.injective))
    have w704948 : S.Finite := finite_of_encard_le_coe w279961
    have w477261 : range u ∪ range t ⊆ (matroid w687479 ℂ).closure (S ∪ range t) := by
      obtain ⟨A, w459112, w571611⟩ :=
        matroid_isFlat_iff.mp ((matroid w687479 ℂ).isFlat_closure (X := S ∪ range t))
      have hmem : ∀ r ∈ Algebra.adjoin B (range t), r ∈ A := fun r hr => by
        induction hr using Algebra.adjoin_induction with
        | mem y hy =>
          rw [← SetLike.mem_coe, w459112]
          exact (matroid w687479 ℂ).subset_closure _ (v983919 _) (subset_union_right hy)
        | algebraMap b =>
          rw [← SetLike.mem_coe, w459112]
          exact (matroid w687479 ℂ).closure_mono subset_union_left (hBS b b.2)
        | add y z _ _ hy hz => exact A.add_mem hy hz
        | mul y z _ _ hy hz => exact A.mul_mem hy hz
      rintro _ (⟨i, rfl⟩ | hy)
      · apply w571611
        have hui := IntermediateField.isAlgebraic_adjoin_iff.mp (w767786 i)
        let : Algebra (Algebra.adjoin B (range t)) A :=
          ((algebraMap (Algebra.adjoin B (range t)) ℂ).codRestrict A
            fun r => hmem r r.2).toAlgebra
        have : IsScalarTower (Algebra.adjoin B (range t)) A ℂ := .of_algebraMap_eq fun _ => rfl
        exact IsAlgebraic.extendScalars (R := Algebra.adjoin B (range t)) (S := A)
          (fun a b hab => Subtype.val_injective (congrArg (fun z : A => (z : ℂ)) hab)) hui
      · exact (matroid w687479 ℂ).subset_closure _ (v983919 _) (subset_union_right hy)
    obtain ⟨hind, hdis⟩ := w120910 w704948 (finite_range t) hUT w477261 (by
      rw [encard_union_eq hd, hu.encard_range, ht.encard_range, ENat.card_eq_coe_fintype_card,
        ENat.card_eq_coe_fintype_card]
      exact add_le_add_left w279961 _)
    exact (algebraicIndependent_subtype_range ht).mp (w329975 hSB hBS hind hdis)

end w439130.w611278.v274497

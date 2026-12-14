import Mathlib
import R.M94334
import R.M25534
import R.M73586
import R.M66304
import R.M09965
import R.M97060
import R.M97966
import R.M29553
import R.M20108
import R.M55916
import R.M95754
import R.M17658
import R.M12810
import R.M91027
import R.M37445
import R.M42939
import R.M20838
import R.M65158
import R.M63390
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w050575 {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ v932612 L J) : IsClosed C := by
  have h : w127129 C (↑(w265349 L J).support : Set ↥Y) :=
    (w050688 L J C).1 hC
  have hclosed : IsClosed (↑(w265349 L J).support : Set ↥Y) :=
    (w265349 L J).support.2
  have w005232 : closure C = C :=
    h.2.2 (closure C) h.1.closure subset_closure (closure_minimal h.2.1 hclosed)
  exact isClosed_of_closure_subset w005232.subset

theorem w740098 {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ v932612 L J) : IsIrreducible C := by
  have h : w127129 C (↑(w265349 L J).support : Set ↥Y) :=
    (w050688 L J C).1 hC
  exact h.1

theorem w317474 {Y : Scheme.{u}}
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ v932612 L J) :
    IsGenericPoint (w740098 hC).genericPoint C := by
  have w005232 : closure C = C := (w050575 hC).closure_eq
  have h : closure {(w740098 hC).genericPoint} = closure C := by
    simp
  exact h.trans w005232

theorem w828090 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ v932612 L J) :
    w477513 I C = w900427 I (w740098 hC).genericPoint := by
  unfold w477513
  exact dif_pos (w740098 hC)

theorem w083282 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {C : Set ↥Y} (h : IsIrreducible C) : w477513 I C = w900427 I h.genericPoint := by
  unfold w477513
  exact dif_pos h

theorem w493484 {Y : Scheme.{u}} (I : Y.IdealSheafData) {S : Set ↥Y}
    (hS : IsIrreducible S) {C : Set ↥Y} (hC : IsIrreducible C)
    (w005232 : closure S = closure C) : w477513 I S = w477513 I C := by
  rw [w083282 I hS, w083282 I hC]
  have e1 : closure ({hS.genericPoint} : Set ↥Y) = closure S := by simp
  have e2 : closure ({hC.genericPoint} : Set ↥Y) = closure C := by simp
  have h1 : closure ({hS.genericPoint} : Set ↥Y) = closure ({hC.genericPoint} : Set ↥Y) := by
    rw [e1, e2, w005232]
  rw [(inseparable_iff_closure_eq.mpr h1).eq]

private theorem w242729 {Y : Scheme.{u}} (x : ↥Y) :
    x ∈ (⊥ : Y.IdealSheafData).support := by
  rw [w049242, w785511]
  exact bot_le

private theorem w182039 {Y : Scheme.{u}} {I J : Y.IdealSheafData} {x : ↥Y}
    (hI : x ∈ I.support) (w513829 : x ∈ J.support) : x ∈ (I ⊔ J).support := by
  rw [w049242] at hI w513829 ⊢
  rw [w862858]
  exact sup_le hI w513829

private theorem w590752 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (x : ↥Y) (S : Finset (Fin L.length)) (hx : ∀ j ∈ S, x ∈ (L.get j).support) :
    x ∈ (S.sup fun j => L.get j).support := by
  revert hx
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.sup_empty]
    exact w242729 x
  · intro a s ha ih hS
    rw [Finset.sup_insert]
    exact w182039 (hS a (Finset.mem_insert_self a s))
      (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))

theorem w834449 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (x : ↥Y) (hx : ∀ j ∈ J, x ∈ (L.get j).support) :
    x ∈ (w265349 L J).support := by
  have he : w265349 L J = J.sup fun j => L.get j :=
    (w303932 L J).trans (Finset.sup_eq_iSup J fun j => L.get j).symm
  rw [he]
  exact w590752 L x J hx

theorem w588695 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ v932612 T.boundary J) (i : Fin T.boundary.length) :
    C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J :=
  w012606.w285878 T hT.valid J C hC i

theorem w628220 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ v932612 T.boundary J) (i : Fin T.boundary.length) :
    (w740098 hC).genericPoint ∈ (T.boundary.get i).support ↔ i ∈ J := by
  have hgen : closure {(w740098 hC).genericPoint} = C :=
    w317474 hC
  have hsub := w588695 w012606 hT hC i
  have w005232 : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
    (T.boundary.get i).support.2
  constructor
  · intro hx
    refine hsub.1 ?_
    have hx' : ({(w740098 hC).genericPoint} : Set ↥T.scheme) ⊆
        (↑(T.boundary.get i).support : Set ↥T.scheme) := Set.singleton_subset_iff.2 hx
    have w752566 := w005232.closure_subset_iff.2 hx'
    rwa [hgen] at w752566
  · intro hi
    have hmem : (w740098 hC).genericPoint ∈
        closure ({(w740098 hC).genericPoint} : Set ↥T.scheme) :=
      subset_closure rfl
    rw [hgen] at hmem
    exact hsub.2 hi hmem

theorem w816263 {T : w933046.{u}} (hT : T.v225906)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ v932612 T.boundary J) (c : ℕ) (hc : (c : ℕ∞) ≤ w477513 T.ideal C) :
    C ⊆ w185976 T.ideal c := by
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hT.smooth
  have hmem : (w740098 hC).genericPoint ∈ w185976 T.ideal c := by
    rw [w995370, ← w828090 T.ideal hC]
    exact hc
  have hclosed : IsClosed (w185976 T.ideal c) :=
    w016028 T.base T.w011900 T.ideal c
  have h2 : closure ({(w740098 hC).genericPoint} : Set ↥T.scheme) = C :=
    w317474 hC
  have hsub :
      closure ({(w740098 hC).genericPoint} : Set ↥T.scheme) ⊆
        w185976 T.ideal c :=
    closure_minimal (Set.singleton_subset_iff.2 hmem) hclosed
  rw [← h2]
  exact hsub

def w617651 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y) :
    Finset (Fin L.length) :=
  @Finset.filter _ (fun j => x ∈ (L.get j).support) (Classical.decPred _) Finset.univ

theorem w619209 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y)
    (j : Fin L.length) : j ∈ w617651 L x ↔ x ∈ (L.get j).support := by
  simp [w617651]

theorem w822099 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (x : ↥X) (L : List X.IdealSheafData) :
    w900427 (L.foldr (· * ·) ⊤) x = (L.map (fun I => w900427 I x)).sum := by
  induction L with
  | nil => simp [w915864]
  | cons I L ih => simp [w539693 k p, ih]

theorem w486057 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T) (U : T.scheme.Opens)
    (a : Fin T.boundary.length → ℕ)
    (w295639 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (x : ↥T.scheme) (hx : x ∈ U) :
    w900427 T.ideal x =
      ∑ j : Fin T.boundary.length,
        (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hT.valid.smooth
  have : AlgebraicGeometry.Smooth U.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U.ι ≫ T.w011900) := inferInstance
  have h1 : w900427 (T.ideal.comap U.ι) ⟨x, hx⟩ = w900427 T.ideal x :=
    w682443 T.base T.w011900 U.ι T.ideal ⟨x, hx⟩
  have h2 : w900427 (T.ideal.comap U.ι) ⟨x, hx⟩
      = ∑ i : Fin T.boundary.length,
          w900427 ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := by
    rw [w295639, w822099 T.base (U.ι ≫ T.w011900) ⟨x, hx⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have h3 : ∀ i : Fin T.boundary.length,
      w900427 ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩
        = (a i : ℕ∞) *
            (↑(T.boundary.get i).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
    intro i
    have w921203 : T.boundary.get i ∈ T.boundary := by simp
    have hcomap : w900427 ((T.boundary.get i).comap U.ι) ⟨x, hx⟩
        = w900427 (T.boundary.get i) x :=
      w682443 T.base T.w011900 U.ι (T.boundary.get i) ⟨x, hx⟩
    rw [w839362 T.base (U.ι ≫ T.w011900) ((T.boundary.get i).comap U.ι) (a i) ⟨x, hx⟩,
      hcomap]
    by_cases hmem : x ∈ (T.boundary.get i).support
    · have w181343 : x ∈ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [w012606.w744815 T hT.valid (T.boundary.get i) w921203 x hmem,
        Set.indicator_of_mem w181343]
    · have w181343 : x ∉ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [(w392610 (T.boundary.get i) x).2 hmem,
        Set.indicator_apply, if_neg w181343]
  calc w900427 T.ideal x = w900427 (T.ideal.comap U.ι) ⟨x, hx⟩ := h1.symm
    _ = ∑ i : Fin T.boundary.length,
          w900427 ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := h2
    _ = ∑ j : Fin T.boundary.length,
          (a j : ℕ∞) *
            (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x :=
        Finset.sum_congr rfl fun i _ => h3 i

private theorem w349821 {α : Type u} (s : Set α) (x : α) (h : x ∉ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 0 := by
  simp [Set.indicator, h]

private theorem w162990 {α : Type u} (s : Set α) (x : α) (h : x ∈ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 1 := by
  simp [Set.indicator, h]

theorem w494606 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T) {J : Finset (Fin T.boundary.length)}
    {C : Set ↥T.scheme} (hC : C ∈ v932612 T.boundary J) {x : ↥T.scheme} (hxC : x ∈ C)
    (U : T.scheme.Opens) (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (w295639 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    w477513 T.ideal C = ((∑ j ∈ J, a j : ℕ) : ℕ∞) := by
  have hgen : closure ({(w740098 hC).genericPoint} : Set ↥T.scheme) = C :=
    w317474 hC
  have w466078 : (w740098 hC).genericPoint ∈ U := by
    by_contra hnot
    have h2 : C ⊆ (↑U : Set ↥T.scheme)ᶜ := by
      rw [← hgen]
      exact closure_minimal (Set.singleton_subset_iff.2 hnot)
        (TopologicalSpace.Opens.isOpen U).isClosed_compl
    exact h2 hxC hxU
  obtain ⟨ξ, w472461, w272338, w981180⟩ :
      ∃ ξ : ↥T.scheme, w477513 T.ideal C = w900427 T.ideal ξ ∧ ξ ∈ U ∧
        ∀ j : Fin T.boundary.length, (ξ ∈ (T.boundary.get j).support ↔ j ∈ J) :=
    ⟨(w740098 hC).genericPoint,
      w828090 T.ideal hC, w466078,
      fun j => w628220 w012606 hT hC j⟩
  rw [w472461, w486057 w012606 hT U a w295639 ξ w272338]
  have w579418 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)), j ∉ J →
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ = 0 := by
    intro j _ hj
    have h1 : ξ ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := fun hm => hj ((w981180 j).1 hm)
    rw [w349821 _ ξ h1, mul_zero]
  have w313712 : ∀ j ∈ J,
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ
        = (a j : ℕ∞) := by
    intro j hj
    have h1 : ξ ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) := (w981180 j).2 hj
    rw [w162990 _ ξ h1, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ J) w579418, Finset.sum_congr rfl w313712]
  exact (Nat.cast_sum J a).symm

theorem w807524 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T) (x : ↥T.scheme) (U : T.scheme.Opens)
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (w295639 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    w900427 T.ideal x = ((∑ j ∈ w617651 T.boundary x, a j : ℕ) : ℕ∞) := by
  classical
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)),
      j ∉ w617651 T.boundary x →
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x = 0 := by
    intro j _ hj
    have hx : x ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := by
      intro hmem
      exact hj ((w619209 T.boundary x j).2 hmem)
    rw [Set.indicator_apply, if_neg hx, mul_zero]
  have h1 : ∀ j ∈ w617651 T.boundary x,
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x
        = (a j : ℕ∞) := by
    intro j hj
    have hx : x ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
      (w619209 T.boundary x j).1 hj
    rw [Set.indicator_apply, if_pos hx]
    exact mul_one _
  rw [w486057 w012606 hT U a w295639 x hxU, Nat.cast_sum,
    ← Finset.sum_subset (Finset.subset_univ (w617651 T.boundary x)) h2]
  exact Finset.sum_congr rfl h1

private theorem w314223 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ) (J : Finset (Fin L.length)) (C : Set ↥Y)
    (h : w549788 I m L r J C) : C ∈ v932612 L J := by
  unfold w549788 at h
  simp only [w050688] at h ⊢
  tauto

theorem w758989 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T) :
    {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ∃ r : ℕ, w549788 T.ideal T.mult T.boundary r p.1 p.2}.Finite := by
  classical
  have hfin : (⋃ J : Finset (Fin T.boundary.length),
      (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme)) ''
        v932612 T.boundary J).Finite :=
    Set.finite_iUnion fun J =>
      Set.Finite.image
        (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme))
        (w012606.w267414 T hT.valid J)
  refine hfin.subset ?_
  rintro ⟨J, C⟩ ⟨r, w000358⟩
  have hmem : C ∈ v932612 T.boundary J :=
    w314223 T.ideal T.mult T.boundary r J C w000358
  exact Set.mem_iUnion.2 ⟨J, Set.mem_image_of_mem _ hmem⟩

private theorem w795165 {a : ℕ∞} {B : ℕ} (h : a ≤ (B : ℕ∞)) : a < ⊤ :=
  h.trans_lt (ENat.natCast_lt_top B)

theorem w913842 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T) {r : ℕ}
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (w000358 : w549788 T.ideal T.mult T.boundary r J C) :
    w477513 T.ideal C < ⊤ := by
  have hC : C ∈ v932612 T.boundary J := by
    unfold w549788 at w000358
    tauto
  obtain ⟨B, hB⟩ :=
    w012606.w798392 T hT.valid T.ideal hT.valid.w388907
  rw [w828090 T.ideal hC]
  exact w795165 (hB _)

private theorem w346769 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    w814858 I m L =
      sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        w549788 I m L r J C} := rfl

theorem w539173 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData)
    (hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      w549788 I m L r J C) :
    1 ≤ w814858 I m L ∧
      (∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        w549788 I m L (w814858 I m L) J C) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ (J : Finset (Fin L.length)) (C : Set ↥Y),
        w549788 I m L r J C → w814858 I m L ≤ r) := by
  classical
  have w713276 : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      w549788 I m L r J C}.Nonempty := hex
  have hmem : w814858 I m L ∈ {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      w549788 I m L r J C} := by
    rw [w346769 I m L]
    exact Nat.sInf_mem w713276
  obtain ⟨h1, h2⟩ := hmem
  refine ⟨h1, h2, ?_⟩
  intro r hr J C w000358
  rw [w346769 I m L]
  exact Nat.sInf_le ⟨hr, J, C, w000358⟩

theorem w306423 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    w814858 I m L = 0 ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        w549788 I m L r J C := by
  rw [w346769 I m L, Nat.sInf_eq_zero]
  constructor
  · rintro (h0 | hempty) hex
    · obtain ⟨h1, -⟩ := h0
      omega
    · obtain ⟨r, hr⟩ := hex
      have h2 : r ∈ (∅ : Set ℕ) := by
        rw [← hempty]
        exact hr
      exact (Set.mem_empty_iff_false r).mp h2
  · intro w713276
    refine Or.inr ?_
    ext r
    constructor
    · intro hr
      exact (w713276 ⟨r, hr⟩).elim
    · intro hr
      exact ((Set.mem_empty_iff_false r).mp hr).elim

theorem w397180 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : w814858 I m L ≠ 0) : 1 ≤ w814858 I m L :=
  Nat.pos_of_ne_zero h

theorem w786215 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : w814858 I m L ≠ 0) :
    ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), w549788 I m L (w814858 I m L) J C := by
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      w549788 I m L r J C := by
    by_contra hc
    exact h ((w306423 I m L).2 hc)
  exact (w539173 I m L hex).2.1

private theorem w390588 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    w265872 I m L =
      ⨆ J : Finset (Fin L.length), ⨆ C : Set ↥Y,
        ⨆ _ : w549788 I m L (w814858 I m L) J C, w477513 I C :=
  rfl

theorem w259122 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    (∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        w549788 T.ideal T.mult T.boundary (w814858 T.ideal T.mult T.boundary) J C ∧
          w477513 T.ideal C = w265872 T.ideal T.mult T.boundary) ∧
      (∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        w549788 T.ideal T.mult T.boundary (w814858 T.ideal T.mult T.boundary) J C →
          w477513 T.ideal C ≤ w265872 T.ideal T.mult T.boundary) ∧
      ((T.mult : ℕ∞) ≤ w265872 T.ideal T.mult T.boundary) ∧
      w265872 T.ideal T.mult T.boundary < ⊤ := by
  classical
  obtain ⟨J₁, C₁, w573297⟩ := w786215 T.ideal T.mult T.boundary h
  have hsub : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        w549788 T.ideal T.mult T.boundary (w814858 T.ideal T.mult T.boundary) p.1 p.2} ⊆
      {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        ∃ r : ℕ, w549788 T.ideal T.mult T.boundary r p.1 p.2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨w814858 T.ideal T.mult T.boundary, hp⟩
  have hfin : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      w549788 T.ideal T.mult T.boundary (w814858 T.ideal T.mult T.boundary)
        p.1 p.2}.Finite :=
    (w758989 w012606 hT).subset hsub
  have w713276 : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      w549788 T.ideal T.mult T.boundary (w814858 T.ideal T.mult T.boundary)
        p.1 p.2}.Nonempty := ⟨(J₁, C₁), w573297⟩
  obtain ⟨p₀, w489349, w945344⟩ :=
    Set.exists_max_image _
      (fun q : Finset (Fin T.boundary.length) × Set ↥T.scheme => w477513 T.ideal q.2) hfin w713276
  have w909845 : w549788 T.ideal T.mult T.boundary (w814858 T.ideal T.mult T.boundary)
      p₀.1 p₀.2 := w489349
  have w036682 : w265872 T.ideal T.mult T.boundary = w477513 T.ideal p₀.2 := by
    rw [w390588]
    refine le_antisymm ?_ ?_
    · apply iSup_le
      intro J
      apply iSup_le
      intro C
      apply iSup_le
      intro hc
      exact w945344 (J, C) hc
    · exact le_iSup_of_le p₀.1 (le_iSup_of_le p₀.2 (le_iSup_of_le w909845 le_rfl))
  refine ⟨⟨p₀.1, p₀.2, w909845, w036682.symm⟩, ?_, ?_, ?_⟩
  · intro J C hc
    rw [w036682]
    exact w945344 (J, C) hc
  · rw [w036682]
    have hcomp := w909845
    unfold w549788 at hcomp
    exact hcomp.2.2
  · rw [w036682]
    exact w913842 w012606 hT w909845

theorem w369102 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : Finset (Fin T.boundary.length), w912014 T.ideal T.mult T.boundary J := by
  obtain ⟨J, C, w000358, w472461⟩ := (w259122 w012606 hT h).1
  refine ⟨J, ?_⟩
  unfold w912014
  exact ⟨C, w000358, w472461⟩

private theorem w192048 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    w737638 I m L =
      sSup {c : ℕ | ∃ J : Finset (Fin L.length), w912014 I m L J ∧ w836307 J = c} := rfl

private theorem w307639 {Y : Scheme.{u}} {I : Y.IdealSheafData}
    {m : ℕ} {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} (w513829 : w912014 I m L J) :
    J.card = w814858 I m L := by
  unfold w912014 at w513829
  obtain ⟨C, w000358, -⟩ := w513829
  unfold w549788 at w000358
  exact w000358.1

theorem w590766 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    w912014 T.ideal T.mult T.boundary (w488380 T.ideal T.mult T.boundary) ∧
      ∀ J : Finset (Fin T.boundary.length), w912014 T.ideal T.mult T.boundary J →
        ¬ List.Lex (· < ·) (w067216.w797292 J)
            (w067216.w797292 (w488380 T.ideal T.mult T.boundary)) := by
  classical
  obtain ⟨w847787, w632629⟩ := w369102 w012606 hT h
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      w912014 T.ideal T.mult T.boundary J ∧ w836307 J = c} := by
    refine Set.Finite.bddAbove (Set.Finite.subset
      (Set.finite_range (fun J : Finset (Fin T.boundary.length) => w836307 J)) ?_)
    rintro c ⟨J, -, rfl⟩
    exact Set.mem_range_self J
  have w713276 : {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      w912014 T.ideal T.mult T.boundary J ∧ w836307 J = c}.Nonempty :=
    ⟨w836307 w847787, ⟨w847787, w632629, rfl⟩⟩
  have hex : ∃ J : Finset (Fin T.boundary.length),
      w912014 T.ideal T.mult T.boundary J ∧
        w836307 J = w737638 T.ideal T.mult T.boundary := by
    have hmem : w737638 T.ideal T.mult T.boundary ∈
        {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
          w912014 T.ideal T.mult T.boundary J ∧ w836307 J = c} := by
      rw [w192048]
      exact Nat.sSup_mem w713276 hbdd
    exact hmem
  have w550578 : w912014 T.ideal T.mult T.boundary (w488380 T.ideal T.mult T.boundary) ∧
      w836307 (w488380 T.ideal T.mult T.boundary)
        = w737638 T.ideal T.mult T.boundary := by
    unfold w488380
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨w550578.1, ?_⟩
  intro J w513829 w371607
  have hcard : J.card = (w488380 T.ideal T.mult T.boundary).card := by
    rw [w307639 w513829, w307639 w550578.1]
  have hlt : w836307 (w488380 T.ideal T.mult T.boundary) < w836307 J :=
    (w067216.w649483 J (w488380 T.ideal T.mult T.boundary) hcard).2
      w371607
  have hle : w836307 J ≤ w836307 (w488380 T.ideal T.mult T.boundary) := by
    rw [w550578.2, w192048]
    exact le_csSup hbdd ⟨J, w513829, rfl⟩
  exact absurd hlt (not_lt.2 hle)

theorem w473536 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    (w488380 T.ideal T.mult T.boundary).card = w814858 T.ideal T.mult T.boundary := by
  have w113067 := (w590766 w012606 hT h).1
  unfold w912014 at w113067
  obtain ⟨C, w000358⟩ := w113067
  unfold w549788 at w000358
  tauto

theorem w046162 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : w814858 I m L = 0) : w842287 I m L = ⊤ := by
  unfold w842287
  simp [h]

def w833911 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Set ↥Y) :=
  {C : Set ↥Y |
    w549788 I m L (w814858 I m L) (w488380 I m L) C ∧
      w477513 I C = w265872 I m L}

theorem w226698 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (C : Set ↥Y) :
    C ∈ w833911 I m L ↔
      w549788 I m L (w814858 I m L) (w488380 I m L) C ∧
        w477513 I C = w265872 I m L :=
  Iff.rfl

theorem w023270 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    w833911 I m L ⊆ v932612 L (w488380 I m L) := by
  intro C hC
  exact w314223 I m L (w814858 I m L) (w488380 I m L) C
    ((w226698 I m L C).1 hC).1

theorem w249848 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T) :
    IsOpen (⇑(w265349 T.boundary (w488380 T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      ⋃₀ w833911 T.ideal T.mult T.boundary) :=
  w012606.w262428 T hT.valid _ _
    (w023270 T.ideal T.mult T.boundary)

theorem w016026 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    w970183 I m L = ⋃₀ w833911 I m L := by
  ext x
  simp [w970183, w833911, Set.mem_sUnion]

theorem w008339 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T) :
    IsOpen (⇑(w265349 T.boundary (w488380 T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      w970183 T.ideal T.mult T.boundary) := by
  rw [w016026]
  exact w249848 w012606 hT

private theorem w850357 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (S : Set ↥(w265349 L J).subscheme)
    (w214820 : S = ⇑(w265349 L J).subschemeι ⁻¹' ⋃₀ 𝒞)
    (hS : IsOpen S) (w825371 : IsOpen (⇑(w265349 L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    w666864 (w265349 L J).subschemeι S hS = w890471 L J 𝒞 w825371 := by
  subst w214820
  rfl

theorem w525109 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    w842287 T.ideal T.mult T.boundary =
      w890471 T.boundary (w488380 T.ideal T.mult T.boundary)
        (w833911 T.ideal T.mult T.boundary)
        (w249848 w012606 hT) := by
  have hc : w814858 T.ideal T.mult T.boundary ≠ 0 ∧
      IsOpen (⇑(w265349 T.boundary (w488380 T.ideal T.mult T.boundary)).subschemeι ⁻¹'
        w970183 T.ideal T.mult T.boundary) :=
    ⟨h, w008339 w012606 hT⟩
  unfold w842287
  rw [dif_pos hc]
  exact w850357 T.boundary (w488380 T.ideal T.mult T.boundary)
    (w833911 T.ideal T.mult T.boundary) _
    (by rw [w016026]) _ _

theorem w927588 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    (↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme) =
      w970183 T.ideal T.mult T.boundary := by
  rw [w016026 T.ideal T.mult T.boundary,
    w525109 w012606 hT h]
  exact w012606.w321578 T hT.valid _ _
    (w023270 T.ideal T.mult T.boundary) _

theorem w971657 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    (w970183 T.ideal T.mult T.boundary).Nonempty := by
  have w113067 := (w590766 w012606 hT h).1
  unfold w912014 at w113067
  obtain ⟨C, w000358, w472461⟩ := w113067
  have hmem : C ∈ w833911 T.ideal T.mult T.boundary :=
    (w226698 T.ideal T.mult T.boundary C).2 ⟨w000358, w472461⟩
  have hC : C ∈ v932612 T.boundary (w488380 T.ideal T.mult T.boundary) :=
    w314223 T.ideal T.mult T.boundary
      (w814858 T.ideal T.mult T.boundary) (w488380 T.ideal T.mult T.boundary) C w000358
  obtain ⟨x, hx⟩ := (w740098 hC).1
  refine ⟨x, ?_⟩
  rw [w016026 T.ideal T.mult T.boundary]
  exact Set.mem_sUnion.2 ⟨C, hmem, hx⟩

theorem w835321 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    w842287 T.ideal T.mult T.boundary ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx⟩ := w971657 w012606 hT h
  have hsupp := w927588 w012606 hT h
  have w940419 : x ∈ (↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
    rw [hsupp]
    exact hx
  have hx2 : x ∈ (w842287 T.ideal T.mult T.boundary).support := w940419
  rw [w784718, htop, w708317] at hx2
  exact hx2 rfl

theorem w036516 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    AlgebraicGeometry.Smooth
      ((w842287 T.ideal T.mult T.boundary).subschemeι ≫ T.w011900) := by
  rw [w525109 w012606 hT h]
  exact w012606.w402044 T hT.valid _ _
    (w023270 T.ideal T.mult T.boundary) _

theorem w536827 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    w537593 T.w011900 (w842287 T.ideal T.mult T.boundary) T.boundary := by
  rw [w525109 w012606 hT h]
  exact w012606.w164846 T hT.valid _ _
    (w023270 T.ideal T.mult T.boundary) _

theorem w471561 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    (↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      w185976 T.ideal T.mult := by
  rw [w927588 w012606 hT h,
    w016026 T.ideal T.mult T.boundary]
  rintro x ⟨C, hC, hxC⟩
  have w000358 : w549788 T.ideal T.mult T.boundary (w814858 T.ideal T.mult T.boundary)
      (w488380 T.ideal T.mult T.boundary) C :=
    ((w226698 T.ideal T.mult T.boundary C).1 hC).1
  have hmem : C ∈ v932612 T.boundary (w488380 T.ideal T.mult T.boundary) :=
    w314223 T.ideal T.mult T.boundary
      (w814858 T.ideal T.mult T.boundary) (w488380 T.ideal T.mult T.boundary) C w000358
  have w472461 : (T.mult : ℕ∞) ≤ w477513 T.ideal C := by
    have hcomp := w000358
    unfold w549788 at hcomp
    exact hcomp.2.2
  exact w816263 hT.valid hmem T.mult w472461 hxC

theorem w172066 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    (↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      ⋃ D ∈ T.boundary, (↑D.support : Set ↥T.scheme) := by
  rw [w927588 w012606 hT h,
    w016026 T.ideal T.mult T.boundary]
  intro x hx
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
  have w968920 : C ∈ v932612 T.boundary (w488380 T.ideal T.mult T.boundary) :=
    w023270 T.ideal T.mult T.boundary hC
  have hcard : (w488380 T.ideal T.mult T.boundary).card =
      w814858 T.ideal T.mult T.boundary := w473536 w012606 hT h
  have w713276 : (w488380 T.ideal T.mult T.boundary).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.pos_of_ne_zero h
  obtain ⟨j, hj⟩ := w713276
  have hsub : C ⊆ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
    (w588695 w012606 hT w968920 j).2 hj
  have w921203 : T.boundary.get j ∈ T.boundary := by simp
  exact Set.mem_iUnion₂.2 ⟨T.boundary.get j, w921203, hsub hxC⟩

theorem w423655 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : (w686946 (w842287 T.ideal T.mult T.boundary)).IdealSheafData,
      ((w842287 T.ideal T.mult T.boundary).comap
            (w686946.proj (w842287 T.ideal T.mult T.boundary))) ^ T.mult * J =
        T.ideal.comap (w686946.proj (w842287 T.ideal T.mult T.boundary)) := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hT.valid.smooth
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.v980632
  have : AlgebraicGeometry.IsNoetherian (w686946 (w842287 T.ideal T.mult T.boundary)) :=
    w090975 (w686946.w200027 (w842287 T.ideal T.mult T.boundary))
  have hle : T.ideal ≤ w842287 T.ideal T.mult T.boundary ^ T.mult :=
    w545916 T.w011900 (w842287 T.ideal T.mult T.boundary) T.ideal T.boundary
      (w536827 w012606 hT h) T.mult (w471561 w012606 hT h)
  obtain ⟨J, w513829, -⟩ :=
    w374717
      (w686946.proj (w842287 T.ideal T.mult T.boundary))
      (w842287 T.ideal T.mult T.boundary) T.ideal T.mult
      (w686946.w200027 (w842287 T.ideal T.mult T.boundary)) hle
  exact ⟨J, w513829⟩

theorem w605880 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary ≠ 0) :
    w842287 T.ideal T.mult T.boundary ≠ ⊤ ∧
      AlgebraicGeometry.Smooth
        ((w842287 T.ideal T.mult T.boundary).subschemeι ≫ T.w011900) ∧
      w537593 T.w011900 (w842287 T.ideal T.mult T.boundary) T.boundary ∧
      (↑(w842287 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
        w185976 T.ideal T.mult ∧
      (∃ J : (w686946 (w842287 T.ideal T.mult T.boundary)).IdealSheafData,
        ((w842287 T.ideal T.mult T.boundary).comap
              (w686946.proj (w842287 T.ideal T.mult T.boundary))) ^ T.mult * J =
          T.ideal.comap (w686946.proj (w842287 T.ideal T.mult T.boundary))) :=
  ⟨w835321 w012606 hT h, w036516 w012606 hT h, w536827 w012606 hT h,
    w471561 w012606 hT h,
    w423655 w012606 hT h⟩

theorem w529173 {Y : Scheme.{u}} (S : Set ↥Y) (x : ↥Y) (hx : x ∈ S) :
    ∃ C : Set ↥Y, x ∈ C ∧ w127129 C S := by
  have w523213 : IsPreirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) := by
    intro u v _ _ hu w573381
    obtain ⟨p, hp, hpu⟩ := hu
    obtain ⟨q, hq, hqv⟩ := w573381
    rw [Set.mem_singleton_iff] at hp hq
    subst hp
    subst hq
    exact ⟨(⟨x, hx⟩ : ↥S), rfl, hpu, hqv⟩
  obtain ⟨t, ht, w082701, hmax⟩ := exists_preirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) w523213
  have hxt : (⟨x, hx⟩ : ↥S) ∈ t := w082701 (Set.mem_singleton_iff.2 rfl)
  have hxim : x ∈ Subtype.val '' t := ⟨(⟨x, hx⟩ : ↥S), hxt, rfl⟩
  have w784598 : Subtype.val '' t ⊆ S := by
    rintro y ⟨p, -, rfl⟩
    exact p.2
  have hpre : IsPreirreducible (Subtype.val '' t) := by
    intro u v hu w573381 hu' hv'
    obtain ⟨p, w866758, hpu⟩ := hu'
    obtain ⟨q, w892155, hqv⟩ := hv'
    obtain ⟨p', w232034, w492085⟩ := w866758
    obtain ⟨q', w235145, w943400⟩ := w892155
    have w119212 : p' ∈ Subtype.val ⁻¹' u := by
      rw [Set.mem_preimage, w492085]
      exact hpu
    have w521169 : q' ∈ Subtype.val ⁻¹' v := by
      rw [Set.mem_preimage, w943400]
      exact hqv
    obtain ⟨r, w098450, w640354, hrv⟩ :=
      ht (Subtype.val ⁻¹' u) (Subtype.val ⁻¹' v) (hu.preimage continuous_subtype_val)
        (w573381.preimage continuous_subtype_val) ⟨p', w232034, w119212⟩ ⟨q', w235145, w521169⟩
    exact ⟨(r : ↥Y), ⟨r, w098450, rfl⟩, w640354, hrv⟩
  have hirr : IsIrreducible (Subtype.val '' t) := ⟨⟨x, hxim⟩, hpre⟩
  have w988317 : ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S →
      C' = Subtype.val '' t := by
    intro C' hC' hle w444808
    have w686428 : IsPreirreducible (Subtype.val ⁻¹' C' : Set ↥S) := by
      intro u v hu w573381 hu' hv'
      obtain ⟨u₀, w407711, w108206⟩ : ∃ u₀ : Set ↥Y, IsOpen u₀ ∧ Subtype.val ⁻¹' u₀ = u :=
        isOpen_induced_iff.1 hu
      obtain ⟨v₀, hv₀, w555792⟩ : ∃ v₀ : Set ↥Y, IsOpen v₀ ∧ Subtype.val ⁻¹' v₀ = v :=
        isOpen_induced_iff.1 w573381
      subst w108206
      subst w555792
      obtain ⟨p, hp, hpu⟩ := hu'
      obtain ⟨q, hq, hqv⟩ := hv'
      obtain ⟨y, w895668, w003997, hyv⟩ :=
        hC'.2 u₀ v₀ w407711 hv₀ ⟨(p : ↥Y), hp, hpu⟩ ⟨(q : ↥Y), hq, hqv⟩
      exact ⟨(⟨y, w444808 w895668⟩ : ↥S), w895668, w003997, hyv⟩
    have w743588 : t ⊆ Subtype.val ⁻¹' C' := fun p hp => hle ⟨p, hp, rfl⟩
    have w036682 : Subtype.val ⁻¹' C' = t := hmax _ w686428 w743588
    refine Set.Subset.antisymm ?_ hle
    intro y hy
    refine ⟨(⟨y, w444808 hy⟩ : ↥S), ?_, rfl⟩
    rw [← w036682]
    exact hy
  refine ⟨Subtype.val '' t, hxim, ?_⟩
  show IsIrreducible (Subtype.val '' t) ∧ Subtype.val '' t ⊆ S ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S → C' = Subtype.val '' t
  exact ⟨hirr, w784598, w988317⟩

theorem w055557 {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (x : ↥Y)
    (hx : x ∈ (↑(w265349 L J).support : Set ↥Y)) :
    ∃ C : Set ↥Y, x ∈ C ∧ C ∈ v932612 L J := by
  obtain ⟨C, hxC, hcomp⟩ :=
    w529173 (↑(w265349 L J).support : Set ↥Y) x hx
  exact ⟨C, hxC, (w050688 L J C).2 hcomp⟩

theorem w079985 (w012606 : w565862.{u})
    {T : w933046.{u}} (hT : w067216.w006461 T)
    (h : w814858 T.ideal T.mult T.boundary = 0) :
    w185976 T.ideal T.mult = (∅ : Set ↥T.scheme) := by
  classical
  by_contra w713276
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 w713276
  obtain ⟨U, hxU, a, w295639⟩ := hT.w901108 x hx
  have w098827 : 1 ≤ T.mult := hT.valid.one_le_mult
  have w542088 : (T.mult : ℕ∞) ≤ w900427 T.ideal x := (w995370 _ _ _).1 hx
  have w472461 : w900427 T.ideal x
      = ((∑ j ∈ w617651 T.boundary x, a j : ℕ) : ℕ∞) :=
    w807524 w012606 hT x U hxU a w295639
  have w173942 : (w617651 T.boundary x).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (w617651 T.boundary x) with he | hne'
    · exfalso
      rw [he, Finset.sum_empty] at w472461
      rw [w472461] at w542088
      have hm0 : T.mult ≤ 0 := by exact_mod_cast w542088
      omega
    · exact hne'
  have w431031 : x ∈ (↑(w265349 T.boundary (w617651 T.boundary x)).support :
      Set ↥T.scheme) :=
    w834449 T.boundary (w617651 T.boundary x) x
      fun j hj => (w619209 T.boundary x j).1 hj
  obtain ⟨C, hxC, hcomp⟩ :=
    w529173
      (↑(w265349 T.boundary (w617651 T.boundary x)).support : Set ↥T.scheme) x w431031
  have w485066 : C ∈ v932612 T.boundary (w617651 T.boundary x) :=
    (w050688 T.boundary (w617651 T.boundary x) C).2 hcomp
  have w486666 : w477513 T.ideal C
      = ((∑ j ∈ w617651 T.boundary x, a j : ℕ) : ℕ∞) :=
    w494606 w012606 hT w485066 hxC U hxU a w295639
  have w222079 : (T.mult : ℕ∞) ≤ w477513 T.ideal C := by
    rw [w486666, ← w472461]
    exact w542088
  have w000358 : w549788 T.ideal T.mult T.boundary
      (w617651 T.boundary x).card (w617651 T.boundary x) C := by
    unfold w549788
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · assumption
    · assumption
  have w168209 : ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      w549788 T.ideal T.mult T.boundary r J C := (w306423 _ _ _).1 h
  have hcard : 1 ≤ (w617651 T.boundary x).card := by
    have hpos := Finset.card_pos.2 w173942
    omega
  exact w168209 ⟨(w617651 T.boundary x).card, hcard,
    w617651 T.boundary x, C, w000358⟩

theorem w803944 {T : w933046.{u}} (hT : T.v225906)
    (h : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    w814858 T.ideal T.mult T.boundary = 0 := by
  rw [w306423]
  rintro ⟨r, hr, J, C, w000358⟩
  have hC : C ∈ v932612 T.boundary J := by
    unfold w549788 at w000358
    tauto
  have w472461 : (T.mult : ℕ∞) ≤ w477513 T.ideal C := by
    unfold w549788 at w000358
    exact w000358.2.2
  have hsub : C ⊆ w185976 T.ideal T.mult :=
    w816263 hT hC T.mult w472461
  obtain ⟨x, hx⟩ := (w740098 hC).1
  rw [h] at hsub
  exact (Set.mem_empty_iff_false x).mp (hsub hx)

def w992990 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Finset (Fin L.length) × Set ↥Y) :=
  {p : Finset (Fin L.length) × Set ↥Y |
    w549788 I m L (w814858 I m L) p.1 p.2 ∧ w477513 I p.2 = w265872 I m L}

theorem w047894 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (p : Finset (Fin L.length) × Set ↥Y) :
    p ∈ w992990 I m L ↔
      w549788 I m L (w814858 I m L) p.1 p.2 ∧ w477513 I p.2 = w265872 I m L :=
  Iff.rfl

theorem w733359 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T) :
    (w992990 T.ideal T.mult T.boundary).Finite := by
  refine (w758989 w012606 hT).subset ?_
  rintro ⟨J, C⟩ ⟨w000358, -⟩
  exact ⟨w814858 T.ideal T.mult T.boundary, w000358⟩

theorem w434424 (w012606 : w565862.{u}) {T : w933046.{u}}
    (hT : w067216.w006461 T) :
    (w833911 T.ideal T.mult T.boundary).Finite :=
  (w012606.w267414 T hT.valid (w488380 T.ideal T.mult T.boundary)).subset
    (w023270 T.ideal T.mult T.boundary)

end w947660

end

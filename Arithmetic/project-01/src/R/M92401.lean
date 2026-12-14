import Mathlib
import R.M97060
import R.M29553
import R.M12810
import R.M27196
import R.M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660.w315883

structure w339716 (W : Scheme.{u}) where
  S : Set ↥W
  w596062 : ↥W
  pt : ↥W
  w791581 : IsClosed S
  w193529 : IsIrreducible S
  w192654 : IsGenericPoint w596062 S
  w267537 : pt ∈ S

structure w114367 (V : w432399.{u}) : Prop where
  w536769 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), w900427 (V W T) x = 1
  w095326 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p)
  w124747 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      w208929 (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((V W T).subschemeι ≫ p) →
        Smooth ((V H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p)))
  w916818 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      Smooth ((V U.toScheme S).subschemeι ≫ (U.ι ≫ p))

def w458848 (V : w432399.{u}) {k : Type u} [Field k] [CharZero k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∀ C : w339716 W, Smooth p → m = 1 →
    Smooth ((V W ⟨C.S, C.w791581⟩).subschemeι ≫ p) →
    (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S) →
    C.w596062 ∉ (Z.support : Set ↥W) →
    Disjoint C.S Mem →
    (∀ x ∈ C.S, w529250 I (V W ⟨C.S, C.w791581⟩) x) →
    C.pt ∈ (Z.support : Set ↥W) → False

theorem w978313 {V : w432399.{u}} (hV : w391966 V)
    (W : Scheme.{u}) (N : W.IdealSheafData) (T : Set ↥W) (hT : IsClosed T)
    (w763468 : ∀ x ∈ T, w529250 N (V W ⟨T, hT⟩) x) :
    T ⊆ (N.support : Set ↥W) := by
  intro x hx
  rw [w289650 hV (w763468 x hx), hV.w898731 W ⟨T, hT⟩]
  exact hx

private theorem w530641 {V : w432399.{u}} (hV : w391966 V)
    (W : Scheme.{u}) (U : W.Opens) (T : Set ↥W) (hT : IsClosed T)
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T) :
    ∀ E ∈ irreducibleComponents ↥(U.toScheme), ¬ E ⊆ U.ι.base ⁻¹' T := by
  intro E hE hsub
  have w266947 : IsIrreducible E := hE.1
  have hrange := hV.range_ι W U
  have hcont : Continuous ⇑U.ι.base := (hV.w789881 W U).continuous
  have w775804 : ∀ y : ↥(U.toScheme), U.ι.base y ∈ (U : Set ↥W) := by
    intro y
    rw [← hrange]
    exact Set.mem_range_self y
  obtain ⟨w253539, hy0⟩ := w266947.nonempty
  have w102701 : IsIrreducible (U.ι.base '' E) := w266947.image _ hcont.continuousOn
  obtain ⟨w065886, w631332, w142865, w561382⟩ :=
    exists_preirreducible (closure (U.ι.base '' E)) w102701.closure.2
  have w060049 : IsIrreducible w065886 := ⟨w102701.closure.1.mono w142865, w631332⟩
  have w230561 : w065886 ∈ irreducibleComponents ↥W :=
    ⟨w060049, fun u hu w336062 => (w561382 u hu.2 w336062).le⟩
  have w478534 : E ⊆ U.ι.base ⁻¹' w065886 := by
    intro y hy
    exact w142865 (subset_closure ⟨y, hy, rfl⟩)
  have hZU : (w065886 ∩ (U : Set ↥W)).Nonempty := ⟨U.ι.base w253539, w478534 hy0, w775804 w253539⟩
  have w081647 : IsIrreducible (w065886 ∩ (U : Set ↥W)) :=
    w947660.w971929 w060049 (hV.w340944 W U) hZU
  have w300138 : (w065886 ∩ (U : Set ↥W)) ⊆ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact Set.inter_subset_right
  have hPirr : IsIrreducible (U.ι.base ⁻¹' (w065886 ∩ (U : Set ↥W))) :=
    w947660.w459638 (hV.w789881 W U) w081647 w300138
  have w788995 : U.ι.base ⁻¹' (w065886 ∩ (U : Set ↥W)) = U.ι.base ⁻¹' w065886 := by
    ext y
    constructor
    · intro hy
      exact hy.1
    · intro hy
      exact ⟨hy, w775804 y⟩
  rw [w788995] at hPirr
  have w647901 : U.ι.base ⁻¹' w065886 ⊆ E := hE.2 hPirr w478534
  have hZT : w065886 ∩ (U : Set ↥W) ⊆ T := by
    rintro x ⟨w859824, hxU⟩
    rw [← hrange] at hxU
    obtain ⟨y, rfl⟩ := hxU
    exact hsub (w647901 w859824)
  have w407894 : IsClosed w065886 := isClosed_of_mem_irreducibleComponents w065886 w230561
  refine hcomp w065886 w230561 ?_
  rw [← w947660.w239424 w407894 w060049 (hV.w340944 W U) hZU]
  exact closure_minimal hZT hT

private theorem w046279 {V : w432399.{u}} (hV : w391966 V)
    (hG : w114367 V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} (C : w339716 W)
    (hp : Smooth p)
    (w387345 : Smooth ((V W ⟨C.S, C.w791581⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (w763468 : ∀ x ∈ C.S, w529250 I (V W ⟨C.S, C.w791581⟩) x)
    {x : ↥W} (hx : x ∈ C.S) : w900427 I x = 1 := by
  rw [hV.w563547 W I (V W ⟨C.S, C.w791581⟩) x (w763468 x hx)]
  exact hG.w536769 k W p hp ⟨C.S, C.w791581⟩ C.w193529 w387345 hcomp x hx

theorem w103657 {V : w432399.{u}} (hV : w391966 V)
    (hG : w114367 V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (I Z : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (C : w339716 W) (U : W.Opens) (w719162 : C.pt ∈ (U : Set ↥W))
    (w668883 : w458848 V U.toScheme (U.ι ≫ p) (I.comap U.ι) m
      (U.ι.base ⁻¹' Mem) (Z.comap U.ι))
    (hp : Smooth p) (hm : m = 1)
    (w387345 : Smooth ((V W ⟨C.S, C.w791581⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.w596062 ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (w763468 : ∀ x ∈ C.S, w529250 I (V W ⟨C.S, C.w791581⟩) x)
    (w167635 : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have hcont : Continuous ⇑U.ι.base := (hV.w789881 W U).continuous
  have hrange := hV.range_ι W U
  have w104056 : C.w596062 ∈ (U : Set ↥W) :=
    (C.w192654.mem_open_set_iff (hV.w340944 W U)).mpr ⟨C.pt, C.w267537, w719162⟩
  have w605196 : C.w596062 ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact w104056
  have w182140 : C.pt ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact w719162
  obtain ⟨w253539, hy0⟩ := w605196
  obtain ⟨w223984, hy1⟩ := w182140
  have w750336 : IsClosed (U.ι.base ⁻¹' C.S) := C.w791581.preimage hcont
  have w728969 : IsGenericPoint w253539 (U.ι.base ⁻¹' C.S) :=
    w947660.w172683 (hV.w789881 W U).toIsInducing
      C.w192654 hy0
  have w820398 : IsIrreducible (U.ι.base ⁻¹' C.S) := by
    rw [← w728969]
    exact isIrreducible_singleton.closure
  have w899670 : w223984 ∈ U.ι.base ⁻¹' C.S := by
    show U.ι.base w223984 ∈ C.S
    rw [hy1]
    exact C.w267537
  refine w668883 ⟨U.ι.base ⁻¹' C.S, w253539, w223984, w750336, w820398, w728969, w899670⟩
    (hG.w095326 k W p U hp) hm
    (hG.w916818 k W p U ⟨C.S, C.w791581⟩ ⟨U.ι.base ⁻¹' C.S, w750336⟩ rfl w387345)
    (w530641 hV W U C.S C.w791581 hcomp) ?_ ?_ ?_ ?_
  · intro hmem
    apply hxi
    have h1 : (1 : ℕ∞) ≤ w900427 (Z.comap U.ι) w253539 :=
      (w723165 (Z.comap U.ι) w253539).mpr hmem
    rw [hV.w682443 W U Z w253539, hy0] at h1
    exact (w723165 Z C.w596062).mp h1
  · rw [Set.disjoint_left]
    intro y hy hy2
    exact (Set.disjoint_left.mp hdisj hy) hy2
  · intro y hy
    have h1 := hV.w646332 W U I (V W ⟨C.S, C.w791581⟩) y (w763468 _ hy)
    rw [hV.w829596 W ⟨C.S, C.w791581⟩ U ⟨U.ι.base ⁻¹' C.S, w750336⟩ rfl] at h1
    exact h1
  · have h1 : (1 : ℕ∞) ≤ w900427 Z C.pt := (w723165 Z C.pt).mpr w167635
    rw [← hy1, ← hV.w682443 W U Z w223984] at h1
    exact (w723165 (Z.comap U.ι) w223984).mp h1

private theorem w512195 {V : w432399.{u}} (hV : w391966 V)
    (hG : w114367 V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (N Z : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (C : w339716 W) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (w719162 : C.pt ∈ (U : Set ↥W))
    (hH : w208929 (U.ι ≫ p) H)
    (w055025 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (w208075 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (J : Option ((H.subscheme).IdealSheafData))
    (w979399 : J = none →
      IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (w948225 : ∀ w094256, J = some w094256 → w378854 w094256)
    (w218904 : ∀ w094256, J = some w094256 → ∀ x : ↥(H.subscheme),
      (H.subschemeι ≫ U.ι).base x ∉ Mem →
      ∃ V' : (H.subscheme).Opens, x ∈ V' ∧
        w094256.comap V'.ι = ((N.comap U.ι).comap H.subschemeι).comap V'.ι)
    (ih : ∀ w094256, J = some w094256 →
      w458848 V H.subscheme (H.subschemeι ≫ (U.ι ≫ p)) w094256 μ
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) ((Z.comap U.ι).comap H.subschemeι))
    (hp : Smooth p) (hm : μ = 1)
    (w387345 : Smooth ((V W ⟨C.S, C.w791581⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.w596062 ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (w763468 : ∀ x ∈ C.S, w529250 N (V W ⟨C.S, C.w791581⟩) x)
    (w167635 : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have w076151 : C.w596062 ∈ C.S := C.w192654.mem
  have w687052 : w900427 N C.w596062 = 1 :=
    w046279 hV hG C hp w387345 hcomp w763468 w076151
  have w390842 : C.w596062 ∈ (N.support : Set ↥W) :=
    (w723165 N C.w596062).mp (le_of_eq w687052.symm)
  cases w513829 : J with
  | none =>
    exact w320091 hV W N Z
      ⟨C.S, C.S, C.w596062, C.w596062, C.pt, C.w791581, C.w791581, C.w193529, C.w193529, C.w192654,
        C.w192654, C.w267537, C.w267537⟩ U H w719162 w167635 w208075 w055025 (w979399 w513829) hxi w390842
  | some w094256 =>
    have w213212 := ih w094256 w513829
    have w104056 : C.w596062 ∈ (U : Set ↥W) :=
      (C.w192654.mem_open_set_iff (hV.w340944 W U)).mpr ⟨C.pt, C.w267537, w719162⟩
    have w619914 : C.S ⊆ (N.support : Set ↥W) :=
      w978313 hV W N C.S C.w791581 w763468
    have w510423 : (U.ι.base ⁻¹' C.S) ⊆ (H.support : Set ↥(U.toScheme)) := by
      intro y hy
      apply w055025
      rw [w947660.w799235]
      exact w619914 hy
    obtain ⟨w253539, hy0⟩ := w588405 hV W U H C.S w510423 C.w596062 w104056 w076151
    obtain ⟨w223984, hy1⟩ := w588405 hV W U H C.S w510423 C.pt w719162 C.w267537
    have w750336 : IsClosed ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      w842746 hV W U H C.S C.w791581
    have w728969 : IsGenericPoint w253539 ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      w456726 hV W U H C.S C.w596062 C.w192654 w253539 hy0
    have w820398 : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) := by
      rw [← w728969]
      exact isIrreducible_singleton.closure
    have w899670 : w223984 ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      show (H.subschemeι ≫ U.ι).base w223984 ∈ C.S
      rw [hy1]
      exact C.w267537
    have w646015 : ∀ x ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S,
        w529250 w094256 (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, w750336⟩) x := by
      intro x hx
      have h1 : w529250 ((N.comap U.ι).comap H.subschemeι)
          (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, w750336⟩) x :=
        hV.w288071 W N U H ⟨C.S, C.w791581⟩
          ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, w750336⟩ x rfl w510423 (w763468 _ hx)
      have h2 : w529250 w094256 ((N.comap U.ι).comap H.subschemeι) x :=
        w218904 w094256 w513829 x (Set.disjoint_left.mp hdisj hx)
      exact hV.w578147 H.subscheme w094256 ((N.comap U.ι).comap H.subschemeι)
        (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, w750336⟩) x h2 h1
    have w597632 : ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) ⊆ (w094256.support : Set ↥(H.subscheme)) :=
      w978313 hV H.subscheme w094256 ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        w750336 w646015
    have w330850 : ∀ E ∈ irreducibleComponents ↥(H.subscheme),
        ¬ E ⊆ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      intro E hE w985351
      exact hV.w148031 H.subscheme w094256 (w948225 w094256 w513829) E hE
        (w985351.trans w597632)
    have hsupp : ∀ x : ↥(H.subscheme),
        x ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) ↔
          (H.subschemeι ≫ U.ι).base x ∈ (Z.support : Set ↥W) := by
      intro x
      constructor
      · intro hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [w947660.w799235] at hx
          exact hx
        have h2 : (U.ι.base (H.subschemeι.base x)) ∈ (Z.support : Set ↥W) := by
          rw [w947660.w799235] at h1
          exact h1
        rw [hV.base_comp]
        exact h2
      · intro hx
        rw [hV.base_comp] at hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [w947660.w799235]
          exact hx
        rw [w947660.w799235]
        exact h1
    have w787637 : w253539 ∉ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      intro hmem
      apply hxi
      have h1 := (hsupp w253539).mp hmem
      rw [hy0] at h1
      exact h1
    have w575759 : w223984 ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      refine (hsupp w223984).mpr ?_
      rw [hy1]
      exact w167635
    have w133940 : Disjoint ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) := by
      rw [Set.disjoint_left]
      intro x hx hx2
      exact (Set.disjoint_left.mp hdisj hx) hx2
    have hsmooth : Smooth (H.subschemeι ≫ (U.ι ≫ p)) :=
      ((w887372 (U.ι ≫ p) H).mp hH).2
    have w953762 : Smooth ((V H.subscheme
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, w750336⟩).subschemeι ≫
        (H.subschemeι ≫ (U.ι ≫ p))) :=
      hG.w124747 k W p U H hH ⟨C.S, C.w791581⟩
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, w750336⟩ rfl w510423 w387345
    exact w213212 ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, w253539, w223984, w750336, w820398, w728969, w899670⟩
      hsmooth hm w953762 w330850 w787637 w133940 w646015 w575759

theorem w372894 {V : w432399.{u}} (hV : w391966 V)
    (hG : w114367 V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : w515323 W p I m Mem Z) :
    w458848 V W p I m Mem Z := by
  refine w515323.rec
    (motive_1 := fun W p I m Mem Z _ => w458848 V W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => w458848 V W p N μ Mem Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z w032197 C hp hm w387345 hcomp hxi hdisj w763468 w167635
    exact (Set.disjoint_left.mp hdisj C.w267537) (w032197 w167635)
  · intro W p I m Mem Z w304552 C hp hm w387345 hcomp hxi hdisj w763468 w167635
    omega
  · intro W p I m Mem Z M N μ hI hM w952903 hZc w632393 ih C hp hm w387345 hcomp hxi hdisj w763468 w167635
    have hIN : ∀ x ∈ C.S, w529250 I N x := by
      intro x hx
      have w755455 : x ∉ (M.support : Set ↥W) := fun hmm =>
        (Set.disjoint_left.mp hdisj hx) (hM hmm)
      obtain ⟨Uc, w101688, w787171⟩ :
          ∃ Uc : W.Opens, x ∈ Uc ∧ Disjoint ((Uc : Set ↥W)) (M.support : Set ↥W) :=
        ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, w755455,
          disjoint_compl_left⟩
      refine ⟨Uc, w101688, ?_⟩
      have w019661 : M.comap Uc.ι = ⊤ := w947660.w754318 M Uc w787171
      rw [hI, hV.w918994 W Uc.toScheme Uc.ι M N, w019661, hV.top_mul]
    have w039472 : ∀ x ∈ C.S, w529250 N (V W ⟨C.S, C.w791581⟩) x := fun x hx =>
      hV.w578147 W N I (V W ⟨C.S, C.w791581⟩) x (w457621 (hIN x hx)) (w763468 x hx)
    rcases Nat.lt_or_ge μ 2 with h2 | h2
    · have w556110 : μ = 1 := by omega
      exact ih C hp w556110 w387345 hcomp hxi hdisj w039472 w167635
    · have w472461 : w900427 N C.pt = 1 :=
        w046279 hV hG C hp w387345 hcomp w039472 C.w267537
      have hmem : C.pt ∈ w185976 N μ := hZc w167635
      rw [w947660.w995370, w472461] at hmem
      have hle : μ ≤ 1 := by exact_mod_cast hmem
      omega
  · intro W p I m Mem Z U hU w632393 ih C hp hm w387345 hcomp hxi hdisj w763468 w167635
    have hz : C.pt ∈ Z.support := w167635
    exact w103657 hV hG p I Z m Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm w387345 hcomp hxi hdisj w763468 w167635
  · intro W p N μ Mem Z w032197 C hp hm w387345 hcomp hxi hdisj w763468 w167635
    exact (Set.disjoint_left.mp hdisj C.w267537) (w032197 w167635)
  · intro W p N μ Mem Z w887350 C hp hm w387345 hcomp hxi hdisj w763468 w167635
    omega
  · intro W p N μ Mem Z U hU w632393 ih C hp hm w387345 hcomp hxi hdisj w763468 w167635
    have hz : C.pt ∈ Z.support := w167635
    exact w103657 hV hG p N Z μ Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm w387345 hcomp hxi hdisj w763468 w167635
  · intro W p N μ Mem Z U hU H hH w055025 w208075 J w979399 w948225 w218904 w396427 ih C hp hm w387345 hcomp hxi
      hdisj w763468 w167635
    have hz : C.pt ∈ Z.support := w167635
    exact w512195 hV hG p N Z μ Mem C (U C.pt hz) (H C.pt hz) (hU C.pt hz) (hH C.pt hz)
      (w055025 C.pt hz) (w208075 C.pt hz) (J C.pt hz) (w979399 C.pt hz) (w948225 C.pt hz)
      (w218904 C.pt hz) (fun w094256 w513829 => ih C.pt hz w094256 w513829) hp hm w387345 hcomp hxi hdisj w763468 w167635

end w947660.w315883

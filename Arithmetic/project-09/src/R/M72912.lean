import Mathlib
import R.M29553
import R.M55916
import R.M91027
import R.M53566
import R.M44920
import R.M78032
import R.M37205
import R.M28420
import R.M99844
import R.M81764
import R.M03391
import R.M44529
import R.M37079
import R.M37445
import R.M63390
import R.M01475
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w467152 (hinv : w863653.{u}) : Prop where
  cert : ∀ T : w933046.{u}, w067216.w006461 T →
    ∀ i < (w596037 hinv T).length,
      w515323 ((w596037 hinv T).v482225 i)
        ((w596037 hinv T).w468724 i)
        ((w596037 hinv T).ideal i) T.mult
        ((w596037 hinv T).w157866 i)
        ((w596037 hinv T).center i)
  center_nonempty : ∀ T : w933046.{u}, w067216.w006461 T →
    ∀ i < (w596037 hinv T).length,
      (((w596037 hinv T).center i).support :
        Set ↥((w596037 hinv T).v482225 i)).Nonempty
  w127779 : ∀ T : w933046.{u}, w067216.w006461 T →
    w570236.w814892 (w596037 hinv T)
  w695761 : ∀ T : w933046.{u}, w067216.w006461 T →
    w185976 T.ideal T.mult = ∅ → (w596037 hinv T).length = 0

theorem w546575 {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData)
    (c : ℕ) (w513829 : w185976 J c = ∅) : w185976 (J.comap (eqToHom h)) c = ∅ := by
  rw [w625719, w513829, Set.preimage_empty]

private theorem w768177 (hinv : w863653.{u}) {A B : Scheme.{u}}
    (e : A ≅ B) (J : B.IdealSheafData) (c : ℕ)
    (h : w185976 (J.comap e.hom) c = ∅) : w185976 J c = ∅ := by
  rw [hinv.w193103] at h
  have hb : ∀ y : ↥B, (e.hom) ((e.inv) y) = y := by
    intro y
    calc (e.hom) ((e.inv) y) = (e.inv ≫ e.hom) y := by simp
      _ = (𝟙 B) y := by rw [e.inv_hom_id]
      _ = y := by simp
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨y, hy⟩
  have hmem : (e.inv) y ∈ ⇑e.hom ⁻¹' w185976 J c := by
    have hby : (e.hom) ((e.inv) y) = y := hb y
    simp only [Set.mem_preimage, hby]
    exact hy
  rw [h] at hmem
  simp at hmem

theorem w161378 (hinv : w863653.{u})
    (T : w933046.{u}) (f : w015599.{u}) (h : w185976 T.ideal T.mult = ∅) :
    (w541438 hinv T (w726988 T f)).length = 0 := by
  simp [w541438, h, w201630]

abbrev w082647 (hinv : w863653.{u}) (T : w933046.{u})
    (f : w015599.{u}) : w933046.{u} :=
  w414024 T (w778981 hinv T (w726988 T f))
    ((w778981 hinv T (w726988 T f)).ideal (w778981 hinv T (w726988 T f)).length) T.mult

abbrev w774772 (hinv : w863653.{u}) (T : w933046.{u})
    (f : w015599.{u}) :
    w519411
      ((w778981 hinv T (w726988 T f)).proj (w778981 hinv T (w726988 T f)).length ≫ T.w011900)
      ((w778981 hinv T (w726988 T f)).ideal (w778981 hinv T (w726988 T f)).length) T.mult
      ((w778981 hinv T (w726988 T f)).boundary (w778981 hinv T (w726988 T f)).length) :=
  w519411.w673309 (w596037 hinv (w082647 hinv T f))

theorem w007059 (hinv : w863653.{u}) (T : w933046.{u})
    (f : w015599.{u}) :
    w458997 hinv T (w726988 T f) =
      (w778981 hinv T (w726988 T f)).v986445 (w774772 hinv T f) hinv :=
  w604041 hinv T (w726988 T f)

private theorem w428245 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w570236 p I m E) (i : ℕ)
    (w713276 : (((s.center i).support : Set ↥(s.v482225 i))).Nonempty)
    (hc : w515323 (s.v482225 i) (s.w468724 i) (s.ideal i) m (s.w157866 i) (s.center i)) :
    w474794 m ((w519411.w673309 s).w767405 i) := by
  refine ⟨?_, ?_⟩
  · exact w713276
  · rw [w519411.w798409]
    exact hc

private theorem w328452 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w570236 p I m E) (i : ℕ)
    (hi : i < (w519411.w673309 s).length) : i < s.length := by
  rwa [w519411.w661809] at hi

private theorem w593244 (hG : w649854.{u}) (hinv : w863653.{u})
    (w295639 : w467152 hinv) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (w458997 hinv T (w726988 T A)).length) :
    w474794 T.mult ((w458997 hinv T (w726988 T A)).w767405 i) := by
  have w944725 := w913190 hG hinv hspec hT hdim
  rw [w604041 hinv T (w726988 T A)] at hi ⊢
  refine w519411.w096250 _ _ hinv (fun D => w474794 T.mult D)
    (w627249 hG.w052762 T.mult)
    (w351504 hG hinv hspec hT hdim) ?_ i hi
  intro j hj
  have hj' := w328452
    (w596037 hinv
      (w414024 T (w778981 hinv T (w726988 T A))
        ((w778981 hinv T (w726988 T A)).ideal (w778981 hinv T (w726988 T A)).length) T.mult))
    j hj
  exact w428245
    (w596037 hinv
      (w414024 T (w778981 hinv T (w726988 T A))
        ((w778981 hinv T (w726988 T A)).ideal (w778981 hinv T (w726988 T A)).length) T.mult))
    j
    (w295639.center_nonempty _ w944725 j hj')
    (w295639.cert _ w944725 j hj')

theorem w212717 (hG : w649854.{u}) (hinv : w863653.{u})
    (w295639 : w467152 hinv) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (w541438 hinv T (w726988 T A)).length) :
    (((w541438 hinv T (w726988 T A)).center i).support :
      Set ↥((w541438 hinv T (w726988 T A)).v482225 i)).Nonempty := by
  by_cases w713276 : (w185976 T.ideal T.mult).Nonempty
  · rw [w365948 hinv T (w726988 T A) w713276] at hi ⊢
    exact (w519411.w864846 (w458997 hinv T (w726988 T A)) T.mult
      (w593244 hG hinv w295639 hspec hT hdim)).1 i hi
  · exact absurd (w161378 hinv T A
      (Set.not_nonempty_iff_eq_empty.mp w713276)) (by omega)

theorem w657651 (hG : w649854.{u}) (hinv : w863653.{u})
    (w295639 : w467152 hinv) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (w541438 hinv T (w726988 T A)).length) :
    w515323 ((w541438 hinv T (w726988 T A)).v482225 i)
      ((w541438 hinv T (w726988 T A)).w468724 i)
      ((w541438 hinv T (w726988 T A)).ideal i) T.mult
      ((w541438 hinv T (w726988 T A)).w157866 i)
      ((w541438 hinv T (w726988 T A)).center i) := by
  by_cases w713276 : (w185976 T.ideal T.mult).Nonempty
  · rw [w365948 hinv T (w726988 T A) w713276] at hi ⊢
    exact (w519411.w864846 (w458997 hinv T (w726988 T A)) T.mult
      (w593244 hG hinv w295639 hspec hT hdim)).2 i hi
  · exact absurd (w161378 hinv T A
      (Set.not_nonempty_iff_eq_empty.mp w713276)) (by omega)

private theorem w041054 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d : w519411 p I m E) (i j : ℕ) (h : i = j) (c : ℕ)
    (hh : w185976 (d.ideal i) c = ∅) : w185976 (d.ideal j) c = ∅ := by
  subst h
  exact hh

private theorem w699842 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w570236 p I m E) (c : ℕ) (h : w185976 (s.ideal s.length) c = ∅) :
    w185976 ((w519411.w673309 s).ideal
      (w519411.w673309 s).length) c = ∅ := by
  rw [w519411.w661809, w519411.w908849]
  exact h

private theorem w418609 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : w863653.{u}) (s : w519411 p I m E)
    (t : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (ht : w185976 (t.ideal t.length) m = ∅) :
    w185976 ((s.v986445 t hinv).ideal (s.v986445 t hinv).length) m = ∅ := by
  have hlen : (s.v986445 t hinv).length = s.length + t.length :=
    w519411.w811290 s t hinv
  rcases Nat.eq_zero_or_pos t.length with h0 | hpos
  · refine w041054 (s.v986445 t hinv) s.length (s.v986445 t hinv).length
      (by omega) m ?_
    rw [w519411.w956625, w519411.w473342 s t (le_refl s.length)]
    refine w546575 _ _ _ ?_
    have w846707 : w185976 (t.ideal 0) m = ∅ :=
      w041054 t t.length 0 h0 m ht
    rw [t.w263128] at w846707
    exact w768177 hinv t.isoZero _ _ w846707
  · refine w041054 (s.v986445 t hinv) (s.length + t.length)
      (s.v986445 t hinv).length hlen.symm m ?_
    rw [w519411.w939334 s t hinv hpos]
    exact w546575 _ _ _ ht

theorem w290132 (hG : w649854.{u}) (hinv : w863653.{u})
    (w295639 : w467152 hinv) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) :
    w570236.w814892 (w541438 hinv T (w726988 T A)) := by
  by_cases w713276 : (w185976 T.ideal T.mult).Nonempty
  · have w944725 := w913190 hG hinv hspec hT hdim
    have hres := w295639.w127779 _ w944725
    rw [w570236.w643998, w570236.w433139] at hres
    rw [w365948 hinv T (w726988 T A) w713276, w570236.w643998,
      w570236.w433139, w519411.w610928,
      w519411.w510445, w604041 hinv T (w726988 T A)]
    exact w418609 hinv _ _ (w699842 _ T.mult hres)
  · rw [w570236.w643998, w570236.w433139,
      w161378 hinv T A
        (Set.not_nonempty_iff_eq_empty.mp w713276),
      w570236.w263128, hinv.w193103,
      Set.not_nonempty_iff_eq_empty.mp w713276, Set.preimage_empty]

end w947660

end

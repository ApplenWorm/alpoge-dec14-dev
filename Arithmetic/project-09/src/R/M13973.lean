import Mathlib
import R.M66304
import R.M40120
import R.M09965
import R.M97060
import R.M97966
import R.M26590
import R.M29553
import R.M20108
import R.M95754
import R.M17658
import R.M10459
import R.M16383
import R.M28227
import R.M37921
import R.M88987
import R.M49967
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w840358 {X : Scheme.{u}} (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1.1 := by
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
    trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U, hU⟩

private theorem w808536 {X : Scheme.{u}} {ι : Type}
    (F : ι → X.IdealSheafData) (x : X) (w504786 : Ideal (X.presheaf.stalk x))
    (h : ∀ i, w787969 (F i) x ≤ w504786) : w787969 (iSup F) x ≤ w504786 := by
  obtain ⟨U, w772404⟩ := w840358 x
  have hxU : x ∈ U.1 := w772404
  have w382373 : (iSup F).ideal U = ⨆ i, (F i).ideal U := by
    simp only [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  rw [w259104 _ x U hxU, w382373, (Ideal.gc_map_comap _).l_iSup]
  refine iSup_le fun i => ?_
  rw [← w259104 (F i) x U hxU]
  exact h i

private theorem w720349 (w : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map w).sum = ∑ j ∈ Finset.range n, w j := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

private theorem w743294 {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) (s n : ℕ) :
    ((List.range (n + 1)).map (fun j => f j ^ (if j = 0 then s else 0))).prod = f 0 ^ s := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp

private theorem w234604 {X : Scheme.{u}} (x : X)
    (g : ℕ → X.IdealSheafData) (w : ℕ → ℕ) (h : ∀ j, x ∈ w185976 (g j) (w j)) (l : List ℕ) :
    x ∈ w185976 ((l.map g).prod) ((l.map w).sum) := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [w846722]
      exact Set.mem_univ x
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact w506995 _ _ _ _ ⟨h a, ih⟩

theorem w417554 (k : Type u) [Field k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : Y.IdealSheafData) (m n : ℕ) :
    w185976 A m ⊆ w185976 (w392226 k p A m n) n := by
  intro x hx
  rw [w242306, w616736]
  refine w808536 _ x _ ?_
  rintro ⟨c, hc⟩
  refine (w242306 _ n x).mp ?_
  have key := w234604 x (fun j => w636749 k p j A ^ c j)
      (fun j => c j * (m - j))
      (fun j => w452431 _ _ _
        (w071150 k p A j m hx)) (List.range m)
  have hn : n ≤ ((List.range m).map (fun j => c j * (m - j))).sum := by
    rw [w720349]
    refine le_trans hc (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
  exact w178857 _ hn key

theorem w487529 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData)
    (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    w185976 (A ^ s) (m * s) = w185976 A m := by
  rw [mul_comm]
  exact w520812 k p A hs m

theorem w030060 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m : ℕ)
    {s : ℕ} (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ w392226 k p I m (m * s)) :
    w185976 J (m * s) = w185976 I m := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← w487529 k p I m hs]
    exact w375977 h1 (m * s)
  · exact fun x hx => w375977 h2 (m * s)
      (w417554 k p I m (m * s) hx)

theorem w115464 (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    I ^ s ≤ w392226 k p I m (m * s) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsum : (m' + 1) * s ≤
      ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * (if j = 0 then s else 0) := by
    have h := Finset.sum_eq_single_of_mem (s := Finset.range (m' + 1))
      (f := fun j => (m' + 1 - j) * (if j = 0 then s else 0)) 0
      (Finset.mem_range.mpr (Nat.succ_pos m'))
      (fun b _ hb => by simp [hb])
    rw [h]
    simp
  have hle := le_iSup
    (fun c : {c : ℕ → ℕ // (m' + 1) * s ≤ ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * c j} =>
      ((List.range (m' + 1)).map (fun j => w636749 k p j I ^ (c.1 j))).prod)
    ⟨fun j => if j = 0 then s else 0, hsum⟩
  rw [w616736]
  refine le_trans (le_of_eq ?_) hle
  have := w743294 (fun j => w636749 k p j I) s m'
  rw [this]
  simp

theorem w530902 {m : ℕ} (hm : 1 ≤ m) :
    ∃ r s : ℕ, m - 1 ≤ r ∧ w827359 m = r * w495496 m ∧ 1 ≤ s ∧ w827359 m = m * s := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨1, 1, by omega, ?_, le_rfl, ?_⟩
    · rw [w609792, w568299]
    · rw [w609792]
  · obtain ⟨t, ht⟩ := w128782 m m (by omega) le_rfl
    have w217079 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.mul_zero] at ht
        have hpos := w854141 m
        omega
      · exact h0
    refine ⟨m - 1, (m - 1) * t, le_rfl, w727360 h, ?_, ?_⟩
    · have : 0 < (m - 1) * t := Nat.mul_pos (by omega) w217079
      omega
    · rw [w727360 h, ht]
      ring

private theorem w782112 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : w389887 X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (w937731 : ∀ i, i < d.length → w537593 (d.proj i ≫ p) (d.center i) (d.w512112 E i)) :
    ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      have := hiso
      rw [w389887.v161519]
      infer_instance
  | succ j ih =>
      intro hj
      have := ih (Nat.le_of_succ_le hj)
      have hb := w335140 (w937731 j hj) (d.w422292 j hj)
      rw [w389887.w375097, Category.assoc]
      exact hb

private theorem w442466 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : w389887 X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (w937731 : ∀ i, i < d.length → w537593 (d.proj i ≫ p) (d.center i) (d.w512112 E i)) :
    ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p) := by
  intro i hi
  have := w782112 k p E d hiso w937731 i hi
  infer_instance

private theorem w487583 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P)
    (p₁ : P₁ ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (w512847 : w537593 p Z E)
    (hπ : w718279 π Z) (m s : ℕ) (A B : P.IdealSheafData) (A' B' : P₁.IdealSheafData)
    (hA : A ≤ Z ^ m)
    (hA' : w642662 π Z ^ m * A' = A.comap π)
    (hB' : w642662 π Z ^ (m * s) * B' = B.comap π)
    (h1 : A ^ s ≤ B) (h2 : B ≤ w392226 k p A m (m * s)) :
    A' ^ s ≤ B' ∧ B' ≤ w392226 k p₁ A' m (m * s) := by
  have : IsLocallyNoetherian P₁ := LocallyOfFiniteType.isLocallyNoetherian p₁
  have : LocallyOfFiniteType (π ≫ p) := by
    rw [← hp₁]
    infer_instance
  have hF : w700544 (w642662 π Z) := w861720 hπ
  constructor
  · refine hF.w291051 (m * s) ?_
    have w672386 : (A.comap π) ^ s ≤ B.comap π := by
      rw [← AlgebraicGeometry.Scheme.IdealSheafData.w074049]
      exact Scheme.IdealSheafData.comap_mono π h1
    calc w642662 π Z ^ (m * s) * A' ^ s
        = (w642662 π Z ^ m * A') ^ s := by rw [mul_pow, ← pow_mul]
      _ = (A.comap π) ^ s := by rw [hA']
      _ ≤ B.comap π := w672386
      _ = w642662 π Z ^ (m * s) * B' := hB'.symm
  · refine hF.w291051 (m * s) ?_
    have hct : A' = w419789 π Z A m hπ hA :=
      w088102 π Z A m hπ hA A' hA'
    calc w642662 π Z ^ (m * s) * B' = B.comap π := hB'
      _ ≤ (w392226 k p A m (m * s)).comap π := Scheme.IdealSheafData.comap_mono π h2
      _ ≤ w642662 π Z ^ (m * s) *
            w392226 k p₁ (w419789 π Z A m hπ hA) m (m * s) :=
          w664424 k p π p₁ hp₁ Z E w512847 hπ A m hA (m * s)
      _ = w642662 π Z ^ (m * s) * w392226 k p₁ A' m (m * s) := by rw [hct]

private theorem w227100 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m s : ℕ)
    (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ w392226 k p I m (m * s))
    (E : List X.IdealSheafData) (d : w389887 X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (hft : ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p))
    (w937731 : ∀ i, i < d.length → w537593 (d.proj i ≫ p) (d.center i) (d.w512112 E i))
    (w472461 : ∀ i, i < d.length →
      w185976 (d.w152738 J (m * s) i) (m * s) = w185976 (d.w152738 I m i) m →
      ((d.center i).support : Set ↥(d.obj i)) ⊆ w185976 (d.w152738 I m i) m) :
    (∀ i, i ≤ d.length →
        w185976 (d.w152738 J (m * s) i) (m * s) = w185976 (d.w152738 I m i) m) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        w642662 (d.map i) (d.center i) ^ m * B = (d.w152738 I m i).comap (d.map i)) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        w642662 (d.map i) (d.center i) ^ (m * s) * B =
          (d.w152738 J (m * s) i).comap (d.map i)) := by
  have w387345 : ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) :=
    w782112 k p E d hiso w937731
  have key : ∀ i, i ≤ d.length →
      (d.w152738 I m i) ^ s ≤ d.w152738 J (m * s) i ∧
      ∀ [_hq : LocallyOfFiniteType (d.proj i ≫ p)],
        d.w152738 J (m * s) i ≤
          w392226 k (d.proj i ≫ p) (d.w152738 I m i) m (m * s) := by
    intro i
    induction i with
    | zero =>
        intro _
        constructor
        · simp only [w389887.w987355]
          rw [← AlgebraicGeometry.Scheme.IdealSheafData.w074049]
          exact Scheme.IdealSheafData.comap_mono _ h1
        · intro w190203
          have := w190203
          have := hiso
          simp only [w389887.w987355]
          have heq : (w392226 k p I m (m * s)).comap d.isoZero.hom
              = w392226 k (d.proj 0 ≫ p) (I.comap d.isoZero.hom) m (m * s) :=
            w650907 k p d.isoZero.hom (d.proj 0 ≫ p) rfl I m (m * s)
          rw [← heq]
          exact Scheme.IdealSheafData.comap_mono _ h2
    | succ j ih =>
        intro hj
        have hj' : j < d.length := hj
        have w061180 : j ≤ d.length := Nat.le_of_succ_le hj
        obtain ⟨ih1, ih2⟩ := ih w061180
        have := w387345 j w061180
        have := hft j w061180
        have := hft (j + 1) hj
        have w668382 : w185976 (d.w152738 J (m * s) j) (m * s)
            = w185976 (d.w152738 I m j) m :=
          w030060 k (d.proj j ≫ p) _ _ m hs ih1 ih2
        have w151207 := w472461 j hj' w668382
        have w142865 : d.w152738 I m j ≤ d.center j ^ m :=
          w545916 (d.proj j ≫ p) (d.center j) _ (d.w512112 E j) (w937731 j hj') m w151207
        have w182151 : d.w152738 J (m * s) j ≤ d.center j ^ (m * s) := by
          refine w545916 (d.proj j ≫ p) (d.center j) _ (d.w512112 E j)
            (w937731 j hj') (m * s) ?_
          rw [w668382]
          exact w151207
        have : IsLocallyNoetherian (d.obj (j + 1)) :=
          LocallyOfFiniteType.isLocallyNoetherian (d.proj (j + 1) ≫ p)
        obtain ⟨A1, hA1, -⟩ := w374717 (d.map j) (d.center j)
          (d.w152738 I m j) m (d.w422292 j hj') w142865
        obtain ⟨w971503, hB1, -⟩ := w374717 (d.map j) (d.center j)
          (d.w152738 J (m * s) j) (m * s) (d.w422292 j hj') w182151
        have w888057 : w642662 (d.map j) (d.center j) ^ m * d.w152738 I m (j + 1)
            = (d.w152738 I m j).comap (d.map j) :=
          d.w212573 I m j ⟨A1, hA1⟩
        have w820070 : w642662 (d.map j) (d.center j) ^ (m * s) *
              d.w152738 J (m * s) (j + 1)
            = (d.w152738 J (m * s) j).comap (d.map j) :=
          d.w212573 J (m * s) j ⟨w971503, hB1⟩
        have hp1 : d.proj (j + 1) ≫ p = d.map j ≫ (d.proj j ≫ p) := by
          rw [w389887.w375097, Category.assoc]
        obtain ⟨r1, r2⟩ := w487583 k (d.proj j ≫ p) (d.map j)
          (d.proj (j + 1) ≫ p) hp1
          (d.center j) (d.w512112 E j) (w937731 j hj') (d.w422292 j hj') m s
          (d.w152738 I m j) (d.w152738 J (m * s) j) (d.w152738 I m (j + 1))
          (d.w152738 J (m * s) (j + 1)) w142865 w888057 w820070 ih1 ih2
        refine ⟨r1, ?_⟩
        intro _
        exact r2
  have hcos : ∀ i, i ≤ d.length →
      w185976 (d.w152738 J (m * s) i) (m * s) = w185976 (d.w152738 I m i) m := by
    intro i hi
    have := w387345 i hi
    have := hft i hi
    exact w030060 k (d.proj i ≫ p) _ _ m hs
      (key i hi).1 (key i hi).2
  have w157548 : ∀ i, i < d.length →
      (d.w152738 I m i ≤ d.center i ^ m) ∧
        (d.w152738 J (m * s) i ≤ d.center i ^ (m * s)) := by
    intro i hi
    have := w387345 i (Nat.le_of_succ_le hi)
    have w357802 := w472461 i hi (hcos i (Nat.le_of_succ_le hi))
    constructor
    · exact w545916 (d.proj i ≫ p) (d.center i) _ (d.w512112 E i) (w937731 i hi) m w357802
    · refine w545916 (d.proj i ≫ p) (d.center i) _ (d.w512112 E i)
        (w937731 i hi) (m * s) ?_
      rw [hcos i (Nat.le_of_succ_le hi)]
      exact w357802
  refine ⟨hcos, ?_, ?_⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := w374717 (d.map i) (d.center i)
      (d.w152738 I m i) m (d.w422292 i hi) (w157548 i hi).1
    exact ⟨B, hB⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := w374717 (d.map i) (d.center i)
      (d.w152738 J (m * s) i) (m * s) (d.w422292 i hi) (w157548 i hi).2
    exact ⟨B, hB⟩

theorem w857941 : w532712.{u} := by
  intro k w578897 w053627 w809222 X p hp1 hp2 I m _hm w756082 s hs J h1 h2 E d
  have hiso : AlgebraicGeometry.Smooth d.isoZero.hom := inferInstance
  constructor
  · constructor
    · intro hI
      have hft := w442466 k p E d hiso hI.w164846
      obtain ⟨hc, -, w164435⟩ := w227100 k p I J m s hs h1 h2 E d
        hiso hft hI.w164846 (fun i hi _ => hI.w425098 i hi)
      exact { w133838 := w164435
              w425098 := fun i hi => by
                rw [hc i (Nat.le_of_succ_le hi)]
                exact hI.w425098 i hi
              w402044 := hI.w402044
              w164846 := hI.w164846 }
    · intro w513829
      have hft := w442466 k p E d hiso w513829.w164846
      obtain ⟨hc, w570665, -⟩ := w227100 k p I J m s hs h1 h2 E d
        hiso hft w513829.w164846
        (fun i hi heq => by
          rw [← heq]
          exact w513829.w425098 i hi)
      exact { w133838 := w570665
              w425098 := fun i hi => by
                rw [← hc i (Nat.le_of_succ_le hi)]
                exact w513829.w425098 i hi
              w402044 := w513829.w402044
              w164846 := w513829.w164846 }
  · intro hI i hi
    have hft := w442466 k p E d hiso hI.w164846
    obtain ⟨hc, -, -⟩ := w227100 k p I J m s hs h1 h2 E d
      hiso hft hI.w164846 (fun i hi _ => hI.w425098 i hi)
    exact hc i hi

theorem w677282 : w256386.{u} := by
  intro k w578897 w053627 w809222 X p hp1 hp2 I m hm hmax E d
  obtain ⟨r, s, hr, w795422, hs, hms⟩ := w530902 hm
  have w179694 : w460834 k p I m = w392226 k p I m (m * s) := by rw [w338057, hms]
  have h1 : I ^ s ≤ w460834 k p I m := by
    rw [w179694]
    exact w115464 k p I hm s
  have h2 : w460834 k p I m ≤ w392226 k p I m (m * s) := le_of_eq w179694
  have w715732 := w857941.{u} k X p I m hm hmax s hs
    (w460834 k p I m) h1 h2 E d
  rw [← hms] at w715732
  have he1 : 1 ≤ w827359 m := by
    rw [hms]
    exact Nat.mul_pos hm hs
  refine ⟨w715732.1, w715732.2, ?_, ?_⟩
  · have h5 := w857127.{u} k X p I m hm hmax
      (w827359 m) he1
    rw [w338057]
    exact h5
  · have w376869 := w084917.{u} k X p I m hm hmax r hr
    rw [← w795422] at w376869
    rw [w338057]
    exact w376869

theorem w643785 (h1 : w239589.{u}) (h2 : w533423.{u}) :
    w028962.{u} where
  w677282 := w677282.{u}
  w083098 := h1
  w321189 := h2
  w701586 := w701586.{u}
  w718269 := w718269.{u}
  w857127 :=
    w857127.{u}
  w781348 := w781348.{u}
  w571108 := w571108.{u}
  w084917 := w084917.{u}
  w290880 := w290880.{u}
  w857941 := w857941.{u}

end w947660

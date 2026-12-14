import Mathlib
import R.M25534
import R.M61719
import R.M68617
import R.M97060
import R.M29553
import R.M55916
import R.M29073
import R.M40628
import R.M99909
import R.M80962
import R.M88869
import R.M10459
import R.M91027
import R.M78032
import R.M54386
import R.M28420
import R.M11996
import R.M92362
import R.M49351
import R.M37858
import R.M80040
import R.M59956
import R.M17238
import R.M23214
import R.M62783
import R.M29989
import R.M96559
import R.M47902
import R.M47130
import R.M00782
import R.M89651
import R.M88987
import R.M07460
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M94005
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w486716 (k : Type u) [Field k] {P Y : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) :
    w054139 k (g ≫ p) (A.comap g) μ = (w054139 k p A μ).comap g := by
  unfold w054139
  exact w042610 k p g (μ - 1) A

private theorem w286061 {P Y : Scheme.{u}} (g : Y ⟶ P) (J : P.IdealSheafData)
    (U : P.Opens) (V : Y.Opens) (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) :
    w360251 (J.comap g) V =
      (w360251 J U).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  have key : V.ι ≫ g = (Y.homOfLE hVU ≫ morphismRestrict g U) ≫ U.ι := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  unfold w947660.w360251
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, key]

private theorem w413072 {k : Type u} [Field k] {P Y : Scheme.{u}}
    {p : P ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    {U : P.Opens} {V : Y.Opens} (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) {n : ℕ}
    (c : w624375 p U n) (j : Fin n) :
    ((w624375.w784267 g c).v243971 hVU).w230504 {j} =
      (c.w230504 {j}).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  unfold w947660.w624375.w230504
  simp [w624375.v720014, w624375.w309495]

theorem w636910.w091582 (k : Type u) [Field k] [CharZero k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A H : P.IdealSheafData) (μ : ℕ)
    (h : w636910 k p A μ H) :
    w636910 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  rw [w712406] at h ⊢
  intro y
  obtain ⟨U, w581553, hyU, w869464⟩ := h (g.base y)
  have w996111 : y ∈ (TopologicalSpace.Opens.map g.base).obj U := hyU
  obtain ⟨V, w440107, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset w996111
  refine ⟨V, w440107, hyV, ?_⟩
  rcases w869464 with ⟨hdisj, htop⟩ | ⟨n, c, j, w721131, w171211⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [w193103 k p g A μ, Set.disjoint_left]
      intro a ha w611282
      have ha' : g.base a ∈ w185976 A μ := ha
      exact Set.disjoint_left.mp hdisj ha' (hVU w611282)
    · rw [w286061 g H U V hVU, htop, Scheme.IdealSheafData.comap_top]
  · refine Or.inr ⟨n, (w624375.w784267 g c).v243971 hVU, j, ?_, ?_⟩
    · rw [w286061 g H U V hVU, w721131, w413072 g hVU c j]
    · refine (w776106 _ _ _ _ _ j).mpr ?_
      rw [w486716 k p g A μ,
        w286061 g (w054139 k p A μ) U V hVU,
        w413072 g hVU c j]
      exact Scheme.IdealSheafData.comap_mono _ ((w776106 _ _ _ _ c j).mp w171211)

namespace w337546

def w234254 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ → w196291 A μ →
      w829169 k p (w460834 k p A μ) (w827359 μ)

def w859371 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (Y : Scheme.{u}) (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
      ∀ H : P.IdealSheafData, w636910 k p A μ H →
        w636910 k (g ≫ p) (A.comap g) μ (H.comap g)

theorem w869912 (w361756 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) :
    ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  intro i hi
  have w298583 : AlgebraicGeometry.IsNoetherian (s.w134221.v482225 i) :=
    w570236.w052950 w653086 hV s.w134221 i
      (s.w323744 hi)
  show AlgebraicGeometry.IsLocallyNoetherian (s.w134221.v482225 i)
  infer_instance

theorem w682018 (w254445 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900)) :
    (w461099.w187242 S s hft ([] : List (s.obj s.length).IdealSheafData) 0).v225906 := by
  refine w180780.w048870 w254445 S hV s hft [] 0 ?_
  have w378092 : (S.v538031 s.w134221 s.length).v225906 :=
    w933046.v225906.v538031 w653086 hV s.w134221 s.length
      (s.w323744 (le_refl s.length))
  have h := w378092.w240350
  rw [w933046.w266078, w933046.w180483,
    w570236.w636240, w519411.w559401] at h
  exact h

theorem w133280 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) :
    ∀ D ∈ (s.boundary s.length).take 0,
      w185976 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  simp at hD

private theorem w855769 {α : Type*} :
    ∀ (L : List α) (n : ℕ) (D : α), D ∈ L.take n →
      ∃ i, ∃ hi : i < L.length, i < n ∧ L.get ⟨i, hi⟩ = D := by
  intro L
  induction L with
  | nil =>
    intro n D hD
    simp at hD
  | cons a t ih =>
    intro n D hD
    cases n with
    | zero => simp at hD
    | succ m =>
      have hD' : D ∈ a :: t.take m := hD
      rcases List.mem_cons.mp hD' with rfl | w431364
      · exact ⟨0, by simp, Nat.succ_pos m, rfl⟩
      · obtain ⟨i, hi, w660186, w515234⟩ := ih m D w431364
        exact ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ w660186, w515234⟩

theorem w170747 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) (n : ℕ)
    (h : w180780.w738144 S s n) :
    ∀ D ∈ (s.boundary s.length).take n,
      w185976 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  obtain ⟨i, hi, w660186, w515234⟩ := w855769 (s.boundary s.length) n D hD
  have key := h i w660186 hi
  rw [w515234] at key
  exact key

theorem w630420 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h1 : s.w512112 S.boundary s.length = s.boundary s.length :=
    w519411.w292729 s s.length le_rfl
  have h2 : s.w512112 S.boundary s.length
      = S.boundary.map (s.tow389887.v412612 s.length) ++
        s.w512112 ([] : List S.scheme.IdealSheafData) s.length :=
    w389887.w905246 s.tow389887 S.boundary s.length
  have h5 : S.boundary.length ≤ (s.boundary s.length).length := by
    rw [← h1, h2]
    simp only [List.length_append, List.length_map]
    omega
  simp only [List.nil_append, List.drop_zero]
  omega

theorem w387773 (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    [AlgebraicGeometry.Smooth q] (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞)) :
    ∀ x : ↥(w134973.w616462 S q).scheme,
      w900427 (w134973.w616462 S q).ideal x ≤ (((w134973.w616462 S q).mult : ℕ) : ℕ∞) := by
  have : CharZero S.base := hV.charZero
  have : AlgebraicGeometry.Smooth S.w011900 := hV.smooth
  intro x
  have h : w900427 (S.ideal.comap q) x = w900427 S.ideal (q x) :=
    w682443 S.base S.w011900 q S.ideal x
  exact le_trans (le_of_eq h) (hO (q x))

abbrev w903342 (hinv : w863653.{u}) (T : w933046.{u})
    (A : ℕ → w015599.{u}) (S : w933046.{u}) (n : ℕ) :
    w519411 S.w011900 S.ideal S.mult S.boundary :=
  w302673.w080757 hinv T (fun S' _ i => A i S') S n

theorem w303491 (w254445 : w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (w790002 : P T.dim) (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞)) (w544281 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : w059955 S.w011900 [H])
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    w180780.w464787 S H (w903342 hinv T A S j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      show w180780.w464787 S H (w903342 hinv T A S 0) 0
      have h0 : w903342 hinv T A S 0
          = w819959 S.w011900 S.ideal S.mult S.boundary :=
        w461099.w065790 hinv T (fun S' _ i => A i S') S
      have h1 : (w903342 hinv T A S 0).tow389887 = w389887.empty S.scheme :=
        Eq.trans
          (congrArg
            (fun s : w519411 S.w011900 S.ideal S.mult S.boundary => s.tow389887) h0)
          (w899603 S.w011900 S.ideal S.mult S.boundary)
      have hlen : (w903342 hinv T A S 0).length = 0 :=
        Eq.trans (congrArg (fun d : w389887 S.scheme => d.length) h1)
          (w389887.w183133 S.scheme)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i hi
        exact absurd hi (by omega)
      · exact w180780.w501701 S (w903342 hinv T A S 0) H hH
  | succ n ih =>
      intro hj
      show w180780.w464787 S H (w903342 hinv T A S (n + 1)) (n + 1)
      have hjn : n < S.boundary.length := Nat.lt_of_succ_le hj
      have key : w180780.w464787 S H
          (w302673.w562648 hinv T (fun S' _ i => A i S') S
            (w903342 hinv T A S n) [] 0 n) (n + 1) :=
        w180780.w768468 w254445 hinv P hmono A B hspec T w790002 S hV hO
          w544281 H hH (w903342 hinv T A S n) n hjn (ih (Nat.le_of_succ_le hj))
      have w424931 : w903342 hinv T A S (n + 1)
          = w302673.w562648 hinv T (fun S' _ i => A i S') S
              (w903342 hinv T A S n) [] 0 n :=
        w461099.w526323 hinv T (fun S' _ i => A i S') S n
      rw [w424931]
      exact key

private theorem w095207 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : w129261 X') (s : w129261 X) (ht : t.length = 0) (hs : s.length = 0) :
    w095652 g t s :=
  w462905.w414253
    { comp := fun i hi =>
        eqToHom (congrArg t.v482225 (by omega : i = 0)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.v482225 (by omega : (0 : ℕ) = i))
      comp_zero := by simp
      pullback := fun i hi => absurd hi (by omega)
      length_eq := by rw [ht, hs]
      center_eq := fun i hi => absurd hi (by omega) }

private theorem w670085 (hinv : w863653.{u}) (T : w933046.{u})
    (A : ℕ → w015599.{u}) (S : w933046.{u}) :
    (w903342 hinv T A S 0).w134221.tow129261.length = 0 := by
  have h0 : w903342 hinv T A S 0 = w819959 S.w011900 S.ideal S.mult S.boundary :=
    w461099.w065790 hinv T (fun S' _ i => A i S') S
  have h1 : (w903342 hinv T A S 0).tow389887 = w389887.empty S.scheme :=
    Eq.trans
      (congrArg
        (fun s : w519411 S.w011900 S.ideal S.mult S.boundary => s.tow389887) h0)
      (w899603 S.w011900 S.ideal S.mult S.boundary)
  have hlen : (w903342 hinv T A S 0).length = 0 :=
    Eq.trans (congrArg (fun d : w389887 S.scheme => d.length) h1)
      (w389887.w183133 S.scheme)
  exact hlen

private theorem w084316 (w254445 : w309387.{u}) (S : w933046.{u})
    (hV : S.v225906) (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (w461099.w187242 S s hft extra keep).dim ≤ S.dim := by
  have h : w217395 (s.w134221.v482225 s.length) ≤ S.dim :=
    w254445.w653031 S hV s.w134221 s.length
      (s.w323744 (le_refl s.length))
  show w217395 (w461099.w187242 S s hft extra keep).scheme ≤ S.dim
  rw [w461099.w195418]
  exact h

private theorem w075591 (S : w933046.{u}) {X' : Scheme.{u}}
    (g : X' ⟶ S.scheme) : (w134973.w616462 S g).boundary.length = S.boundary.length := by
  show (List.map (fun D : S.scheme.IdealSheafData => D.comap g) S.boundary).length
      = S.boundary.length
  simp

private theorem w817606 (U : w933046.{u}) {Y : Scheme.{u}}
    (qq : Y ⟶ Spec (CommRingCat.of U.base)) (h : Y ⟶ U.scheme)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) :
    (U.w140027 Y qq h).boundary = L.map (fun w385141 => w385141.comap h) := by
  subst hL
  rfl

private theorem w794146 (U : w933046.{u}) (hU : U.v225906)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) : (U.w430183 L).v225906 := by
  subst hL
  exact hU

private theorem w054675 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (b : w129261 X) (h : (w389887.w572565 b).w817765 p I m E) (hb : b.length = 0) :
    ((w389887.w572565 b).w796055 p I m E h).length = 0 := hb

private theorem w451594 (T : w933046.{u}) (h : T.w498137) :
    ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞) := h

private theorem w465232 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (E : (s.obj s.length).IdealSheafData)
    (inst : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w187242 S s hft extra keep).w011900)
    (h : @w636910 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.w011900) hft (w134973.w674287 S s hft) (w827359 S.mult) E) :
    @w636910 (w461099.w187242 S s hft extra keep).base
      (w461099.w187242 S s hft extra keep).instField
      (w461099.w187242 S s hft extra keep).scheme
      (w461099.w187242 S s hft extra keep).w011900 inst
      (w461099.w187242 S s hft extra keep).ideal
      (w461099.w187242 S s hft extra keep).mult E := h

private theorem w390462 (w254445 : w309387.{u})
    (S : w933046.{u})
    (hV : S.v225906) (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w357067 : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult w357067)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900)) :
    @w636910 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.w011900) hft (w134973.w674287 S s hft) (w827359 S.mult)
      (w302673.w850510 s w357067) := by
  have := hV.charZero
  have := hV.smooth
  have := hV.w921582
  have := w180780.w748699 w254445 S hV s s.length (le_refl s.length)
  have := hft
  have h1 : w636910 S.base (s.proj s.length ≫ S.w011900) (s.ideal s.length)
      S.mult (w302673.w664967 s w357067 s.length) :=
    w449485 w254445 S hV hO w357067 hH s s.length (le_refl s.length)
  rw [w134973.w736841, w302673.w205838]
  exact w180780.w217990 w254445 S.base
    (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult hV.one_le_mult
    (fun x => w134973.w331085 w254445 S hV hO s x)
    (w302673.w664967 s w357067 s.length) h1

private theorem w566317 (w223311 : w859371.{u})
    (w254445 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (t : w519411 (w134973.w616462 S g).w011900 (w134973.w616462 S g).ideal
      (w134973.w616462 S g).mult (w134973.w616462 S g).boundary)
    (D : w462905 g t.w134221.tow129261 s.w134221.tow129261)
    (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w324397 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (w134973.w616462 S g).w011900))
    (w357067 : (s.obj s.length).IdealSheafData)
    (h : @w636910 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.w011900) w657588 (w134973.w674287 S s w657588) (w827359 S.mult) w357067)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (w461099.w187242 S s w657588 extra keep).v225906) :
    @w636910 (w134973.w616462 S g).base (w134973.w616462 S g).instField
      (t.obj t.length) (t.proj t.length ≫ (w134973.w616462 S g).w011900) w324397
      (w134973.w674287 (w134973.w616462 S g) t w324397)
      (w827359 (w134973.w616462 S g).mult) (w357067.comap D.v387898) := by
  have := hV.charZero
  have := w180780.w748699 w254445 S hV s s.length (le_refl s.length)
  have := w657588
  have w387345 : AlgebraicGeometry.Smooth (w134973.w776999 S g s t D) :=
    w134973.w666592 S g s t D
  have w863348 : AlgebraicGeometry.LocallyOfFiniteType
      (w134973.w776999 S g s t D ≫ (s.proj s.length ≫ S.w011900)) := by
    rw [w134973.w809419 S g s t D]
    exact w324397
  have key := w223311 S.base (s.obj s.length) (s.proj s.length ≫ S.w011900) (t.obj t.length)
    (w134973.w776999 S g s t D) (w134973.w674287 S s w657588) (w827359 S.mult)
    (w653332 S.mult) w357067 h
  exact @w381562 S.base S.instField (t.obj t.length)
    (w134973.w776999 S g s t D ≫ (s.proj s.length ≫ S.w011900))
    (t.proj t.length ≫ (w134973.w616462 S g).w011900) w863348 w324397
    ((w134973.w674287 S s w657588).comap (w134973.w776999 S g s t D))
    (w134973.w674287 (w134973.w616462 S g) t w324397)
    (w357067.comap (w134973.w776999 S g s t D)) (w357067.comap (w134973.w776999 S g s t D))
    (w827359 S.mult)
    (w134973.w809419 S g s t D)
    (w134973.w252291 S g s t D w657588 w324397 extra keep hVc) rfl key

private theorem w274548 (w660186 : w938805.w223084.{u})
    (S : w933046.{u}) {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] (hV' : (w134973.w616462 S g).v225906)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (t : w519411 (w134973.w616462 S g).w011900 (w134973.w616462 S g).ideal
      (w134973.w616462 S g).mult (w134973.w616462 S g).boundary)
    (D : w462905 g t.w134221.tow129261 s.w134221.tow129261)
    (w679712 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (w744165 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w324397 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (w134973.w616462 S g).w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (w461099.w187242 S s w657588 extra keep).v225906) :
    (w461099.w187242 (w134973.w616462 S g) t w324397
      (w134973.w546451 S g s t D extra) keep).v225906 := by
  have w387345 : AlgebraicGeometry.Smooth (w134973.w776999 S g s t D) :=
    w134973.w666592 S g s t D
  have w378092 : ((w134973.w616462 S g).v538031 t.w134221 t.length).v225906 :=
    w933046.v225906.v538031 w653086 hV' t.w134221 t.length
      (t.w323744 (le_refl t.length))
  have w364584 := w378092.w004176
  rw [w933046.w266078, w570236.w636240,
    w519411.w559401] at w364584
  have w036135 : AlgebraicGeometry.QuasiCompact
      (w134973.w776999 S g s t D ≫ (s.proj s.length ≫ S.w011900)) := by
    rw [w134973.w809419 S g s t D]
    exact w364584
  have hpb := @w938805.w223084.w358637 w660186
    (w461099.w187242 S s w657588 extra keep) hVc (t.obj t.length)
    (w134973.w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
    (w134973.w776999 S g s t D) w387345 w036135 rfl
  have w676610 : ((w461099.w187242 S s w657588 extra keep).w140027 (t.obj t.length)
      (w134973.w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
      (w134973.w776999 S g s t D)).boundary
      = (extra ++ (s.boundary s.length).drop keep).map
          (fun w385141 => w385141.comap (w134973.w776999 S g s t D)) :=
    w817606 (w461099.w187242 S s w657588 extra keep)
      (w134973.w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
      (w134973.w776999 S g s t D) _
      (w461099.w007961 S s w657588 extra keep)
  have w320434 : (extra ++ (s.boundary s.length).drop keep).map
        (fun w385141 => w385141.comap (w134973.w776999 S g s t D))
      = w134973.w546451 S g s t D extra ++ (t.boundary t.length).drop keep := by
    rw [List.map_append, List.map_drop, w134973.w629402 S g s t D w679712 w744165]
  rw [← w134973.w872266 S g s t D w657588 w324397 extra keep hVc]
  exact w794146 _ hpb _ (w676610.trans w320434)

private theorem w176703 (w254445 : w309387.{u})
    (w660186 : w938805.w223084.{u}) (w006444 : w234254.{u})
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (w790002 : P T.dim) (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞)) (w544281 : S.dim ≤ T.dim)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (keep : ℕ) (w926895 E2 : (s.obj s.length).IdealSheafData)
    (hV1 : (w461099.w187242 S s hft [w926895] keep).v225906)
    (hV2 : (w461099.w187242 S s hft [E2] keep).v225906)
    (hR1 : @w636910 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.w011900) hft (w134973.w674287 S s hft) (w827359 S.mult) w926895)
    (w043364 : @w636910 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.w011900) hft (w134973.w674287 S s hft) (w827359 S.mult) E2)
    (hsep : ∀ w385141 ∈ (s.boundary s.length).take keep,
      w185976 (s.ideal s.length) S.mult ∩ (w385141.support : Set ↥(s.obj s.length)) = ∅) :
    (w302673.w562648 hinv T (fun S' _ i => A i S') S s [w926895] keep
        0).w134221.tow129261.v472058
      (w302673.w562648 hinv T (fun S' _ i => A i S') S s [E2] keep
        0).w134221.tow129261 := by
  classical
  have w748647 : (w461099.w187242 S s hft [w926895] keep).dim ≤ T.dim :=
    le_trans (w084316 w254445 S hV s hft [w926895] keep) w544281
  have w285257 : (w461099.w187242 S s hft [E2] keep).dim ≤ T.dim :=
    le_trans (w084316 w254445 S hV s hft [E2] keep) w544281
  have hj1 : 0 < ([w926895] ++ (s.boundary s.length).drop keep).length := by simp
  have hj2 : 0 < ([E2] ++ (s.boundary s.length).drop keep).length := by simp
  obtain ⟨w815365, hc1, -⟩ := w134973.w063499 w254445 hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [w926895] keep hft w748647
    (hmono _ _ w748647 w790002) hV1 hj1 hsep
  obtain ⟨w399803, w009678, -⟩ := w134973.w063499 w254445 hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E2] keep hft w285257
    (hmono _ _ w285257 w790002) hV2 hj2 hsep
  rw [hc1, w009678]
  by_cases w713276 : (w185976 (s.ideal s.length) S.mult).Nonempty
  · have := hV.charZero
    have := w180780.w748699 w254445 S hV s s.length (le_refl s.length)
    have := hft
    have hmax : w196291 (s.ideal s.length) S.mult :=
      w134973.w562820 w254445 S hV hO s w713276
    have w728985 : (w461099.w187242 S s hft [w926895] keep).boundary
        = w926895 :: (s.boundary s.length).drop keep :=
      w461099.w007961 S s hft [w926895] keep
    have hA1 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (w461099.w187242 S s hft [w926895] keep).w011900],
        w636910 (w461099.w187242 S s hft [w926895] keep).base
          (w461099.w187242 S s hft [w926895] keep).w011900
          (w461099.w187242 S s hft [w926895] keep).ideal
          (w461099.w187242 S s hft [w926895] keep).mult w926895 := by
      intro inst
      exact w465232 S s hft [w926895] keep w926895 inst hR1
    have hA2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (w461099.w187242 S s hft [w926895] keep).w011900],
        w636910 (w461099.w187242 S s hft [w926895] keep).base
          (w461099.w187242 S s hft [w926895] keep).w011900
          (w461099.w187242 S s hft [w926895] keep).ideal
          (w461099.w187242 S s hft [w926895] keep).mult E2 := by
      intro inst
      exact w465232 S s hft [w926895] keep E2 inst w043364
    have w749652 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (w461099.w187242 S s hft [w926895] keep).w011900],
        w829169 (w461099.w187242 S s hft [w926895] keep).base
          (w461099.w187242 S s hft [w926895] keep).w011900
          (w461099.w187242 S s hft [w926895] keep).ideal
          (w461099.w187242 S s hft [w926895] keep).mult := by
      intro inst
      rw [w461099.w218998, w134973.w722761, w134973.w736841]
      exact w006444 S.base (s.obj s.length) (s.proj s.length ≫ S.w011900) (s.ideal s.length)
        S.mult hV.one_le_mult hmax
    have w214820 := w985504.w627862 w660186 P hmono (A 0) B (hspec 0)
      (w461099.w187242 S s hft [w926895] keep) hV1 (hmono _ _ w748647 w790002)
      (w451594 _
        (w134973.w206861 w254445 S hV hV.one_le_mult hO s hft [w926895] keep hV1))
      (fun _ => w134973.w654306 w254445 S hV hV.one_le_mult hO s hft [w926895] keep hV1)
      w749652 ((s.boundary s.length).drop keep) w926895 E2 w728985 hV2 hA1 hA2
    refine w519411.w146189 s _ _ hinv ?_
    exact w129261.v472058.trans
      (w389887.w978116
        (A 0 (w461099.w187242 S s hft [w926895] keep)).tow129261)
      (w129261.v472058.trans w214820
        (w129261.v472058.symm
          (w389887.w978116
            (A 0 (w461099.w187242 S s hft [E2] keep)).tow129261)))
  · have hempty : w185976 (s.ideal s.length) S.mult = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp w713276
    have w239942 : (A 0 (w461099.w187242 S s hft [w926895] keep)).length = 0 :=
      w134973.w718074 w254445 P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [w926895] keep (hmono _ _ w748647 w790002) hV1 hj1 hempty
    have w667311 : (A 0 (w461099.w187242 S s hft [E2] keep)).length = 0 :=
      w134973.w718074 w254445 P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E2] keep (hmono _ _ w285257 w790002) hV2 hj2 hempty
    have e1 := w519411.w804986 s _ hinv
      (w054675 (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (w461099.w187242 S s hft [w926895] keep)).tow129261
        w815365 w239942)
    have e2 := w519411.w804986 s _ hinv
      (w054675 (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (w461099.w187242 S s hft [E2] keep)).tow129261
        w399803 w667311)
    exact w129261.v472058.trans e1 (w129261.v472058.symm e2)

theorem w754330 (w254445 : w309387.{u}) (w660186 : w938805.w223084.{u})
    (w006444 : w234254.{u}) (w223311 : w859371.{u})
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (w790002 : P T.dim)
    (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞)) (w544281 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult H)
    (w643418 : w059955 S.w011900 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Surjective q]
    (hV' : (w134973.w616462 S q).v225906) (w005108 : (w134973.w616462 S q).dim ≤ T.dim)
    (H' : (w134973.w616462 S q).scheme.IdealSheafData)
    (w837062 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (w134973.w616462 S q).w011900],
      w636910 (w134973.w616462 S q).base (w134973.w616462 S q).w011900
        (w134973.w616462 S q).ideal (w134973.w616462 S q).mult H')
    (w966413 : w059955 (w134973.w616462 S q).w011900 [H']) :
    w095652 q
      (w302673.w172145 hinv T (fun S' _ i => A i S') (w134973.w616462 S q)
        H').w134221.tow129261
      (w302673.w172145 hinv T (fun S' _ i => A i S') S H).w134221.tow129261 := by
  classical
  have w494166 := w387773 S q hV hO
  have w236765 : (w134973.w616462 S q).boundary.length = S.boundary.length :=
    w075591 S q
  have key : ∀ n : ℕ, n ≤ S.boundary.length →
      w095652 q
        (w903342 hinv T A (w134973.w616462 S q) n).w134221.tow129261
        (w903342 hinv T A S n).w134221.tow129261 := by
    intro n
    induction n with
    | zero =>
        intro _
        exact w095207 q _ _
          (w670085 hinv T A (w134973.w616462 S q))
          (w670085 hinv T A S)
    | succ m ih =>
        intro hm
        have hm' : m < S.boundary.length := lt_of_lt_of_le (Nat.lt_succ_self m) hm
        have D := (ih (le_of_lt hm')).w071544
        have w657588 := w180780.w961802 w254445 S hV
          (w903342 hinv T A S m) (w903342 hinv T A S m).length le_rfl
        have w324397 := w180780.w961802 w254445
          (w134973.w616462 S q) hV' (w903342 hinv T A (w134973.w616462 S q) m)
          (w903342 hinv T A (w134973.w616462 S q) m).length le_rfl
        have hdim : (w461099.w187242 S (w903342 hinv T A S m) w657588
            ([] : List ((w903342 hinv T A S m).obj
              (w903342 hinv T A S m).length).IdealSheafData) 0).dim ≤ T.dim :=
          le_trans (w084316 w254445 S hV (w903342 hinv T A S m) w657588 [] 0) w544281
        have w880378 : (w461099.w187242 (w134973.w616462 S q)
            (w903342 hinv T A (w134973.w616462 S q) m) w324397
            ([] : List ((w903342 hinv T A (w134973.w616462 S q) m).obj
              (w903342 hinv T A (w134973.w616462 S q) m).length).IdealSheafData)
            0).dim ≤ T.dim :=
          le_trans (w084316 w254445 (w134973.w616462 S q) hV'
            (w903342 hinv T A (w134973.w616462 S q) m) w324397 [] 0) w005108
        have hres := w134973.w519850 S q (w903342 hinv T A S m)
          (w903342 hinv T A (w134973.w616462 S q) m) D w254445 hinv T P A B m (hspec m)
          (fun S' _ i => A i S') (fun _ _ _ => rfl) [] 0 w657588 w324397 hV hV.one_le_mult hO
          (w869912 w254445 S hV (w903342 hinv T A S m)) hV' w494166
          (w869912 w254445 (w134973.w616462 S q) hV'
            (w903342 hinv T A (w134973.w616462 S q) m))
          hdim (hmono _ _ hdim w790002)
          (w682018 w254445 S hV (w903342 hinv T A S m) w657588)
          (w630420 S (w903342 hinv T A S m) m hm')
          (w133280 S (w903342 hinv T A S m))
          w880378 (hmono _ _ w880378 w790002)
          (w682018 w254445 (w134973.w616462 S q) hV'
            (w903342 hinv T A (w134973.w616462 S q) m) w324397)
          (w630420 (w134973.w616462 S q)
            (w903342 hinv T A (w134973.w616462 S q) m) m (by rw [w236765]; exact hm'))
          (w133280 (w134973.w616462 S q)
            (w903342 hinv T A (w134973.w616462 S q) m))
        have e1 : w903342 hinv T A S (m + 1)
            = w302673.w562648 hinv T (fun S' _ i => A i S') S
              (w903342 hinv T A S m) [] 0 m :=
          w461099.w526323 hinv T (fun S' _ i => A i S') S m
        have e2 : w903342 hinv T A (w134973.w616462 S q) (m + 1)
            = w302673.w562648 hinv T (fun S' _ i => A i S') (w134973.w616462 S q)
              (w903342 hinv T A (w134973.w616462 S q) m) [] 0 m :=
          w461099.w526323 hinv T (fun S' _ i => A i S') (w134973.w616462 S q) m
        rw [e1, e2]
        exact hres.elim fun D' => D'.w414253
  have w885611 := w180780.w961802 w254445 S hV
    (w903342 hinv T A S S.boundary.length)
    (w903342 hinv T A S S.boundary.length).length le_rfl
  have w508180 := w180780.w961802 w254445 (w134973.w616462 S q) hV'
    (w903342 hinv T A (w134973.w616462 S q) S.boundary.length)
    (w903342 hinv T A (w134973.w616462 S q) S.boundary.length).length le_rfl
  have hTS := w303491 w254445 hinv P hmono A B hspec T w790002 S hV hO
    w544281 H w643418 S.boundary.length le_rfl
  have w519540 := w303491 w254445 hinv P hmono A B hspec T w790002
    (w134973.w616462 S q) hV' w494166 w005108 H' w966413 (w134973.w616462 S q).boundary.length le_rfl
  rw [w236765] at w519540
  have w761347 := w347917 w254445 S hV hO H
    (@hH hV.w921582) (w903342 hinv T A S S.boundary.length) hTS.2.2
    (w903342 hinv T A S S.boundary.length).length le_rfl
  rw [← w302673.w205838] at w761347
  have w288562 := w180780.w048870 w254445 S hV
    (w903342 hinv T A S S.boundary.length) w885611
    [w302673.w850510 (w903342 hinv T A S S.boundary.length) H]
    S.boundary.length w761347
  have w265009 := w347917 w254445 (w134973.w616462 S q) hV' w494166 H'
    (@w837062 hV'.w921582)
    (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) w519540.2.2
    (w903342 hinv T A (w134973.w616462 S q) S.boundary.length).length le_rfl
  rw [← w302673.w205838, w236765] at w265009
  have w573981 := w180780.w048870 w254445 (w134973.w616462 S q) hV'
    (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) w508180
    [w302673.w850510
      (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) H']
    S.boundary.length w265009
  rw [w461099.w227931, w461099.w227931, w236765]
  have D := (key S.boundary.length le_rfl).w071544
  have w968272 : (w461099.w187242 S (w903342 hinv T A S S.boundary.length) w885611
      [w302673.w850510 (w903342 hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    le_trans (w084316 w254445 S hV (w903342 hinv T A S S.boundary.length) w885611
      [w302673.w850510 (w903342 hinv T A S S.boundary.length) H]
      S.boundary.length) w544281
  have w023507 := w274548 w660186 S q hV'
    (w903342 hinv T A S S.boundary.length)
    (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) D
    (w869912 w254445 S hV (w903342 hinv T A S S.boundary.length))
    (w869912 w254445 (w134973.w616462 S q) hV'
      (w903342 hinv T A (w134973.w616462 S q) S.boundary.length))
    w885611 w508180
    [w302673.w850510 (w903342 hinv T A S S.boundary.length) H]
    S.boundary.length w288562
  have w343240 : (w461099.w187242 (w134973.w616462 S q)
      (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) w508180
      (w134973.w546451 S q (w903342 hinv T A S S.boundary.length)
        (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) D
        [w302673.w850510 (w903342 hinv T A S S.boundary.length) H])
      S.boundary.length).dim ≤ T.dim :=
    le_trans (w084316 w254445 (w134973.w616462 S q) hV'
      (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) w508180 _
      S.boundary.length) w005108
  have w471838 := w134973.w519850 S q
      (w903342 hinv T A S S.boundary.length)
      (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) D w254445 hinv T P A B 0
      (hspec 0) (fun S' _ i => A i S') (fun _ _ _ => rfl)
      [w302673.w850510 (w903342 hinv T A S S.boundary.length) H]
      S.boundary.length
      w885611 w508180 hV hV.one_le_mult hO
      (w869912 w254445 S hV (w903342 hinv T A S S.boundary.length)) hV' w494166
      (w869912 w254445 (w134973.w616462 S q) hV'
        (w903342 hinv T A (w134973.w616462 S q) S.boundary.length))
      w968272 (hmono _ _ w968272 w790002) w288562 (by simp)
      (w170747 S (w903342 hinv T A S S.boundary.length) S.boundary.length hTS.1)
      w343240 (hmono _ _ w343240 w790002) w023507 (by simp)
      (w170747 (w134973.w616462 S q)
        (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) S.boundary.length
        w519540.1)
  have w762506 := w390462 w254445 S hV hO H hH
    (w903342 hinv T A S S.boundary.length) w885611
  have w027072 := w390462 w254445 (w134973.w616462 S q) hV' w494166 H' w837062
    (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) w508180
  have w260424 := w566317 w223311 w254445 S hV q
    (w903342 hinv T A S S.boundary.length)
    (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) D w885611 w508180
    (w302673.w850510 (w903342 hinv T A S S.boundary.length) H) w762506
    [w302673.w850510 (w903342 hinv T A S S.boundary.length) H]
    S.boundary.length w288562
  have he := w176703 w254445 w660186 w006444 hinv P hmono A B hspec T w790002
    (w134973.w616462 S q) hV' w494166 w005108
    (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) w508180 S.boundary.length
    ((w302673.w850510 (w903342 hinv T A S S.boundary.length) H).comap D.v387898)
    (w302673.w850510
      (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) H')
    w023507 w573981 w260424 w027072
    (w170747 (w134973.w616462 S q)
      (w903342 hinv T A (w134973.w616462 S q) S.boundary.length) S.boundary.length w519540.1)
  exact w471838.elim fun D' => w095652.w548173 D'.w414253 he

end w337546

end w947660

end

import Mathlib
import R.M25534
import R.M61719
import R.M68617
import R.M86799
import R.M73645
import R.M97060
import R.M37355
import R.M26590
import R.M29553
import R.M55916
import R.M95754
import R.M40628
import R.M99909
import R.M80962
import R.M88869
import R.M10459
import R.M23363
import R.M91027
import R.M78032
import R.M11996
import R.M69294
import R.M37858
import R.M59956
import R.M17238
import R.M23214
import R.M62783
import R.M29989
import R.M96559
import R.M47902
import R.M35643
import R.M47130
import R.M89651
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w105325 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (pp : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth pp]
    [AlgebraicGeometry.LocallyOfFiniteType pp] (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    w460834 k pp I m = I := by
  subst hm
  exact w568446 k pp I

private theorem w114516 {k : Type u} [Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    w933046.mk k X p I m E = w933046.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

private theorem w412484 (S : w933046.{u}) :
    (w819959 S.w011900 S.ideal S.mult S.boundary).proj
        (w819959 S.w011900 S.ideal S.mult S.boundary).length ≫ S.w011900
      = S.w011900 :=
  Category.id_comp S.w011900

private theorem w835230 (S : w933046.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((w819959 S.w011900 S.ideal S.mult S.boundary).proj
        (w819959 S.w011900 S.ideal S.mult S.boundary).length ≫ S.w011900))
    (extra : List ((w819959 S.w011900 S.ideal S.mult S.boundary).obj
      (w819959 S.w011900 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (w461099.w187242 S (w819959 S.w011900 S.ideal S.mult S.boundary) hft
      extra keep).w011900 = S.w011900 := by
  rw [w461099.w273132]
  exact w412484 S

private theorem w197187 (S : w933046.{u}) (hcz : CharZero S.base)
    (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((w819959 S.w011900 S.ideal S.mult S.boundary).proj
        (w819959 S.w011900 S.ideal S.mult S.boundary).length ≫ S.w011900))
    (w387345 : AlgebraicGeometry.Smooth
      ((w819959 S.w011900 S.ideal S.mult S.boundary).proj
        (w819959 S.w011900 S.ideal S.mult S.boundary).length ≫ S.w011900))
    (extra : List ((w819959 S.w011900 S.ideal S.mult S.boundary).obj
      (w819959 S.w011900 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (w461099.w187242 S (w819959 S.w011900 S.ideal S.mult S.boundary) hft
      extra keep).ideal = S.ideal := by
  have := hcz
  have := hft
  have := w387345
  rw [w134973.w722761]
  exact Eq.trans
    (w105325 S.base
      ((w819959 S.w011900 S.ideal S.mult S.boundary).proj
        (w819959 S.w011900 S.ideal S.mult S.boundary).length ≫ S.w011900)
      ((w819959 S.w011900 S.ideal S.mult S.boundary).ideal
        (w819959 S.w011900 S.ideal S.mult S.boundary).length) S.mult h1)
    (w304653 S.w011900 S.ideal S.mult S.boundary
      (w819959 S.w011900 S.ideal S.mult S.boundary).length)

private theorem w563180 (S : w933046.{u}) (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((w819959 S.w011900 S.ideal S.mult S.boundary).proj
        (w819959 S.w011900 S.ideal S.mult S.boundary).length ≫ S.w011900))
    (extra : List ((w819959 S.w011900 S.ideal S.mult S.boundary).obj
      (w819959 S.w011900 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (w461099.w187242 S (w819959 S.w011900 S.ideal S.mult S.boundary) hft
      extra keep).mult = 1 := by
  rw [w461099.w218998, h1]
  exact w609792

private theorem w562625 (S : w933046.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((w819959 S.w011900 S.ideal S.mult S.boundary).proj
        (w819959 S.w011900 S.ideal S.mult S.boundary).length ≫ S.w011900))
    (extra : List ((w819959 S.w011900 S.ideal S.mult S.boundary).obj
      (w819959 S.w011900 S.ideal S.mult S.boundary).length).IdealSheafData) :
    (w461099.w187242 S (w819959 S.w011900 S.ideal S.mult S.boundary) hft
      extra S.boundary.length).boundary = extra := by
  have hB : (w819959 S.w011900 S.ideal S.mult S.boundary).boundary
      (w819959 S.w011900 S.ideal S.mult S.boundary).length = S.boundary :=
    w376302 S.w011900 S.ideal S.mult S.boundary
      (w819959 S.w011900 S.ideal S.mult S.boundary).length
  have w551031 : List.drop S.boundary.length
      ((w819959 S.w011900 S.ideal S.mult S.boundary).boundary
        (w819959 S.w011900 S.ideal S.mult S.boundary).length) = [] := by
    rw [hB]
    simp
  rw [w461099.w007961, w551031]
  exact List.append_nil extra

private theorem w511608 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : w519411
      ((w819959 p I m E).proj (w819959 p I m E).tow389887.length ≫ p)
      ((w819959 p I m E).ideal (w819959 p I m E).tow389887.length) m
      ((w819959 p I m E).boundary (w819959 p I m E).tow389887.length))
    (hinv : w863653.{u}) :
    ((w819959 p I m E).v986445 t hinv).v751272.v472058 t.v751272 := by
  have w137697 := w519411.w551127 p I m E t hinv
  have e1 := w519411.w083339 ((w819959 p I m E).v986445 t hinv)
  have e2 := w519411.w083339 t
  rw [e1, e2] at w137697
  exact w137697

private theorem w885790 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData)
    (w472461 : ∀ x : ↥P, w900427 A x ≤ ((1 : ℕ) : ℕ∞)) :
    w589244 k p A = ⊤ := by
  have hempty : w185976 A 2 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h2 : ((2 : ℕ) : ℕ∞) ≤ w900427 A x := (w995370 A 2 x).1 hx
    have h21 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := le_trans h2 (w472461 x)
    have w594988 : (2 : ℕ) ≤ 1 := by exact_mod_cast h21
    omega
  have h := w556442 k p A (r := 1) (m := 2) (by norm_num)
  rw [hempty] at h
  have h1 : w185976 (w636749 k p 1 A) 1 = ∅ := h
  have w453135 : w589244 k p A = w636749 k p 1 A := rfl
  rw [w453135]
  refine (AlgebraicGeometry.Scheme.IdealSheafData.w241542 _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy1 : y ∈ w185976 (w636749 k p 1 A) 1 :=
    (w344998 _ y).2 hy
  rw [h1] at hy1
  exact hy1

private theorem w627526 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : m = 1)
    (w472461 : ∀ x : ↥P, w900427 A x ≤ ((1 : ℕ) : ℕ∞)) :
    w829169 k p A m := by
  subst hm
  unfold w947660.w829169
  rw [w885790 k p A w472461]
  have w171211 : w054139 k p A 1 = A := rfl
  rw [w171211]
  simp

private theorem w272681 {X Y : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : Y.Opens} {n : ℕ} (c : w624375 p U n)
    (φ : (V : Scheme.{u}) ⟶ (U : Scheme.{u}))
    (hcs : (φ ≫ c.map) ≫ w382548 k n = V.ι ≫ q)
    (he : AlgebraicGeometry.Etale (φ ≫ c.map)) (S : Finset (Fin n)) :
    (⟨φ ≫ c.map, hcs, he⟩ : w624375 q V n).w230504 S = (c.w230504 S).comap φ := by
  rw [w624375.w165618, w624375.w165618]
  show (w774289 k n S).comap (φ ≫ c.map)
      = ((w774289 k n S).comap c.map).comap φ
  rw [Scheme.IdealSheafData.comap_comp]

theorem w591520 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A D : P.IdealSheafData)
    (w003287 : ∀ x : ↥P, x ∈ D.support →
      ∃ (U : P.Opens) (n : ℕ) (c : w624375 p U n) (j : Fin n),
        x ∈ U ∧ w360251 D U = c.w230504 ({j} : Finset (Fin n)))
    (hDA : D ≤ A) :
    w636910 k p A 1 D := by
  intro x
  by_cases hx : x ∈ D.support
  · obtain ⟨U, n, c, j, hxU, w721131⟩ := w003287 x hx
    obtain ⟨V, w440107, hxV, hVU⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧ V ≤ U :=
      exists_isAffineOpen_mem_and_subset hxU
    refine ⟨V, w440107, hxV, Or.inr ⟨n, c.v243971 hVU, j, ?_, ?_⟩⟩
    · exact w575961 hVU c D ({j} : Finset (Fin n)) w721131
    · rw [w953566,
        ← w575961 hVU c D ({j} : Finset (Fin n)) w721131,
        w830706, w830706]
      exact Scheme.IdealSheafData.comap_mono _ hDA
  · have hclosed : IsClosed ((D.support : Set ↥P)) := D.support.isClosed
    obtain ⟨V, w440107, hxV, hVW⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧
          V ≤ (⟨((D.support : Set ↥P))ᶜ, hclosed.isOpen_compl⟩ : P.Opens) :=
      exists_isAffineOpen_mem_and_subset hx
    have hdisj : Disjoint ((D.support : Set ↥P)) ((V : Set ↥P)) := by
      rw [Set.disjoint_right]
      intro y hyV w492350
      exact (hVW hyV) w492350
    have htop : w360251 D V = ⊤ :=
      (w947660.w914894 _ _).mpr
        (fun y hyV w492350 => Set.disjoint_left.mp hdisj w492350 hyV)
    refine ⟨V, w440107, hxV, Or.inl ⟨?_, htop⟩⟩
    rw [Set.disjoint_left]
    intro y hy hyV
    have h1 : y ∈ D.support :=
      (w723165 D y).1
        (le_trans ((w723165 A y).2 ((w344998 A y).1 hy))
          (w599721 hDA y))
    exact (Set.disjoint_left.mp hdisj h1) hyV

theorem w636910.w473350 {k : Type u} [Field k] [CharZero k]
    {P P' : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A H : P.IdealSheafData}
    (hH : w636910 k p A 1 H) (g : P' ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (hg : w266125.w976215 g) :
    w636910 k (g ≫ p) (A.comap g) 1 (H.comap g) := by
  have : AlgebraicGeometry.Smooth (g ≫ p) := inferInstance
  intro x'
  obtain ⟨U₀, w609518, w642795⟩ := hg x'
  have := w642795
  obtain ⟨U, _, hxU, w869464⟩ := hH (g.base x')
  have w154213 : x' ∈ (g ⁻¹ᵁ U) := hxU
  obtain ⟨V, w440107, hxV, hVW⟩ :
      ∃ V : P'.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x' ∈ V ∧ V ≤ U₀ ⊓ (g ⁻¹ᵁ U) :=
    exists_isAffineOpen_mem_and_subset (⟨w609518, w154213⟩ : x' ∈ U₀ ⊓ (g ⁻¹ᵁ U))
  have w326466 : V ≤ U₀ := le_trans hVW inf_le_left
  have w202929 : V ≤ (g ⁻¹ᵁ U) := le_trans hVW inf_le_right
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = P'.homOfLE w202929 ≫ (g ∣_ U) := ⟨_, rfl⟩
  have hfac : V.ι ≫ g = φ ≫ U.ι := by
    rw [hφ, Category.assoc, morphismRestrict_ι, ← Category.assoc, P'.homOfLE_ι]
  have w871238 : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ g) := by
    have hrw : V.ι ≫ g = P'.homOfLE w326466 ≫ (U₀.ι ≫ g) := by
      rw [← Category.assoc, P'.homOfLE_ι]
    rw [hrw]
    infer_instance
  have : AlgebraicGeometry.IsOpenImmersion (φ ≫ U.ι) := by
    rw [← hfac]
    exact w871238
  have : AlgebraicGeometry.IsOpenImmersion φ :=
    AlgebraicGeometry.IsOpenImmersion.of_comp φ U.ι
  have : AlgebraicGeometry.Etale φ := inferInstance
  have w589785 : ∀ J : P.IdealSheafData,
      w360251 (J.comap g) V = (w360251 J U).comap φ := by
    intro J
    rw [w830706, w830706, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hfac]
  refine ⟨V, w440107, hxV, ?_⟩
  rcases w869464 with ⟨hdisj, htop⟩ | ⟨n, c, j, w721131, w171211⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [w193103 k p g A 1, Set.disjoint_left]
      intro y hy hyV
      exact (Set.disjoint_left.mp hdisj hy) (w202929 hyV)
    · rw [w589785 H, htop]
      simp
  · have := c.w790410
    have hcs : (φ ≫ c.map) ≫ w382548 k n = V.ι ≫ (g ≫ p) := by
      rw [Category.assoc, c.w876678, ← Category.assoc, ← hfac, Category.assoc]
    have he : AlgebraicGeometry.Etale (φ ≫ c.map) := inferInstance
    refine Or.inr ⟨n, ⟨φ ≫ c.map, hcs, he⟩, j, ?_, ?_⟩
    · rw [w589785 H, w721131, w272681 c φ hcs he]
    · rw [w953566, w272681 c φ hcs he, w589785 A]
      exact Scheme.IdealSheafData.comap_mono _ ((w953566 k p A c j).1 w171211)

private theorem w071145 (w254445 : w309387.{u})
    (S : w933046.{u}) (w939350 : S.v225906)
    (w472461 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((w819959 S.w011900 S.ideal S.mult S.boundary).proj
        (w819959 S.w011900 S.ideal S.mult S.boundary).length ≫ S.w011900))
    (L : List ((w819959 S.w011900 S.ideal S.mult S.boundary).obj
      (w819959 S.w011900 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) (D : w933046.{u})
    (w404953 : w461099.w187242 S
      (w819959 S.w011900 S.ideal S.mult S.boundary) hft L keep = D)
    (w415589 : D.v225906) :
    ∀ w567387 : AlgebraicGeometry.LocallyOfFiniteType D.w011900, D.w634298 w567387 := by
  subst w404953
  intro w567387
  exact w134973.w654306 w254445 S w939350 w939350.one_le_mult w472461
    (w819959 S.w011900 S.ideal S.mult S.boundary) hft L keep w415589

private theorem w062658 (w660186 : w938805.w223084.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (w160042 B : w015599.{u})
    (w072002 : w883508 P 0 w160042 B) (S : w933046.{u})
    [CharZero S.base] [AlgebraicGeometry.Smooth S.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType S.w011900]
    (w939350 : S.v225906) (hP : P S.dim)
    (w472461 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hm1 : S.mult = 1) (H₁ H₂ : S.scheme.IdealSheafData) (w700477 : S.boundary = [H₁])
    (hD : ∀ w567387 : AlgebraicGeometry.LocallyOfFiniteType S.w011900, S.w634298 w567387)
    (hV₂ : (S.w430183 [H₂]).v225906)
    (hH₁ : w636910 S.base S.w011900 S.ideal S.mult H₁)
    (hH₂ : w636910 S.base S.w011900 S.ideal S.mult H₂) :
    (w160042 S).tow129261.v472058 (w160042 (S.w430183 [H₂])).tow129261 := by
  have w006444 : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w829169 S.base S.w011900 S.ideal S.mult := by
    intro _i
    refine w627526 S.base S.w011900 S.ideal S.mult hm1 ?_
    intro x
    have hx := w472461 x
    rw [hm1] at hx
    exact hx
  exact w985504.w627862 w660186 P hmono w160042 B w072002 S w939350 hP w472461 hD w006444
    [] H₁ H₂ w700477 hV₂ (by intro _i; exact hH₁) (by intro _i; exact hH₂)

namespace w461099

private theorem w763328 (w254445 : w309387.{u})
    (w660186 : w938805.w223084.{u})
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T)
    (w700477 : T.boundary = []) (w098827 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w636910 T.base T.w011900 T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).v225906)
    (s : w519411 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
      (w679634 T h.valid).mult (w679634 T h.valid).boundary)
    (hs : s = w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
      (w679634 T h.valid).mult (w679634 T h.valid).boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      (s.proj s.length ≫ (w679634 T h.valid).w011900))
    (hVc : (w187242 (w679634 T h.valid) s hft
      [w302673.w850510 s (w347473 T h.valid)]
      (w679634 T h.valid).boundary.length).v225906)
    (w062960 : (w389887.w572565 (A 0 (w187242 (w679634 T h.valid) s hft
        [w302673.w850510 s (w347473 T h.valid)]
        (w679634 T h.valid).boundary.length)).tow129261).w817765
      (s.proj s.length ≫ (w679634 T h.valid).w011900) (s.ideal s.length)
      (w679634 T h.valid).mult (s.boundary s.length))
    (heq : w381094 T h.valid hinv (w266125.w026138 A T)
      = s.v986445 ((w389887.w572565 (A 0 (w187242 (w679634 T h.valid) s hft
          [w302673.w850510 s (w347473 T h.valid)]
          (w679634 T h.valid).boundary.length)).tow129261).w796055
        (s.proj s.length ≫ (w679634 T h.valid).w011900) (s.ideal s.length)
        (w679634 T h.valid).mult (s.boundary s.length) w062960) hinv) :
    w095652 (w830995 T h.valid)
      (w381094 T h.valid hinv (w266125.w026138 A T)).v751272
      (A 0 (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e])).tow129261 := by
  have := h.valid.w921582
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  subst hs
  have := hft
  have w338921 : (w679634 T h.valid).v225906 :=
    w180780.w469634 w254445 P T h
  have w384888 : AlgebraicGeometry.LocallyOfFiniteType (w679634 T h.valid).w011900 :=
    w338921.w921582
  have w413063 : AlgebraicGeometry.Smooth (w679634 T h.valid).w011900 := w338921.smooth
  have w499306 : CharZero (w679634 T h.valid).base := w338921.charZero
  have w707887 : CharZero
      ((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
        (w679634 T h.valid).scheme (w679634 T h.valid).w011900
        (w830995 T h.valid)).base := h.valid.charZero
  have w515154 : AlgebraicGeometry.Smooth
      ((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
        (w679634 T h.valid).scheme (w679634 T h.valid).w011900
        (w830995 T h.valid)).w011900 := w338921.smooth
  have w649465 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
        (w679634 T h.valid).scheme (w679634 T h.valid).w011900
        (w830995 T h.valid)).w011900 := w338921.w921582
  have w150431 := w180780.w438046 w254445 P T h
  have w387345 : AlgebraicGeometry.Smooth
      ((w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary).proj
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary).length ≫
        (w679634 T h.valid).w011900) :=
    w180780.w748699 w254445 (w679634 T h.valid) w338921
      (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary)
      (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary).length le_rfl
  have := w387345
  have w016320 : w029786 T h.valid = T.ideal :=
    w105325 T.base T.w011900 T.ideal T.mult w098827
  have w116253 : (w679634 T h.valid).mult = 1 := by
    rw [w435549]
    show w947660.w827359 T.mult = 1
    rw [w098827]
    exact w609792
  have w425587 : (w679634 T h.valid).ideal = T.ideal.comap (w830995 T h.valid) := by
    rw [w505759, w016320]
  have hqc : AlgebraicGeometry.QuasiCompact (w679634 T h.valid).w011900 :=
    w338921.w004176
  have hsurj : AlgebraicGeometry.Surjective (w830995 T h.valid) :=
    w283586 T h.valid (w254445.w943460 T h.valid h.w916535)
  have w826388 : AlgebraicGeometry.LocallyOfFiniteType
      ((w819959 T.w011900 T.ideal T.mult T.boundary).proj
        (w819959 T.w011900 T.ideal T.mult T.boundary).length ≫ T.w011900) := by
    have hx : AlgebraicGeometry.LocallyOfFiniteType T.w011900 :=
      h.valid.w921582
    rw [w412484 T]
    exact hx
  have w542649 : AlgebraicGeometry.Smooth
      ((w819959 T.w011900 T.ideal T.mult T.boundary).proj
        (w819959 T.w011900 T.ideal T.mult T.boundary).length ≫ T.w011900) := by
    have hx : AlgebraicGeometry.Smooth T.w011900 := h.valid.smooth
    rw [w412484 T]
    exact hx
  have w262767 : List.drop 0
      ((w819959 T.w011900 T.ideal T.mult T.boundary).boundary
        (w819959 T.w011900 T.ideal T.mult T.boundary).length) = [] :=
    (congrArg (List.drop 0)
        (w376302 T.w011900 T.ideal T.mult T.boundary
          (w819959 T.w011900 T.ideal T.mult T.boundary).length)).trans
      ((congrArg (List.drop 0) w700477).trans rfl)
  have w049338 : (w187242 T (w819959 T.w011900 T.ideal T.mult T.boundary) w826388
      [AlgebraicGeometry.Scheme.Hom.ker e] 0).boundary
      = [AlgebraicGeometry.Scheme.Hom.ker e] := by
    rw [w007961, w262767]
    exact List.append_nil [AlgebraicGeometry.Scheme.Hom.ker e]
  have w953061 : w187242 T (w819959 T.w011900 T.ideal T.mult T.boundary) w826388
      [AlgebraicGeometry.Scheme.Hom.ker e] 0
      = T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e] :=
    w114516
      (w835230 T w826388 [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      (w197187 T h.valid.charZero w098827 w826388 w542649
        [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      ((w563180 T w098827 w826388
        [AlgebraicGeometry.Scheme.Hom.ker e] 0).trans w098827.symm)
      w049338
  have w432260 := w071145 w254445 T h.valid h.w916535 w826388
    [AlgebraicGeometry.Scheme.Hom.ker e] 0
    (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]) w953061 hV
  have hpb := w985504.w504585 w660186 P hmono (A 0) B (hspec 0)
    (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]) hV h.w644766 h.w916535 w432260
    (Nat.succ_pos 0) (w679634 T h.valid).scheme (w679634 T h.valid).w011900
    (w830995 T h.valid) (w490376 T h.valid) hqc
    (w020139 T h.valid).symm (fun x _ => hsurj.1 x)
  have w431191 : (w187242 (w679634 T h.valid)
      (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)]
      (w679634 T h.valid).boundary.length).boundary
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)] :=
    w562625 (w679634 T h.valid) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)]
  have w856241 : w187242 (w679634 T h.valid)
      (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)]
      (w679634 T h.valid).boundary.length
      = (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
          (w679634 T h.valid).scheme (w679634 T h.valid).w011900
          (w830995 T h.valid) :=
    w114516
      (w835230 (w679634 T h.valid) hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)]
        (w679634 T h.valid).boundary.length)
      ((w197187 (w679634 T h.valid) w499306 w116253 hft w387345
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)]
        (w679634 T h.valid).boundary.length).trans w425587)
      ((w563180 (w679634 T h.valid) w116253 hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)]
        (w679634 T h.valid).boundary.length).trans w098827.symm)
      w431191
  have w641463 := w071145 w254445 (w679634 T h.valid) w338921
    w150431 hft
    [(AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)]
    (w679634 T h.valid).boundary.length
    ((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
      (w679634 T h.valid).scheme (w679634 T h.valid).w011900
      (w830995 T h.valid)) w856241 hpb.1
  have w994197 : (w187242 (w679634 T h.valid)
      (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary) hft
      [w302673.w850510
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary)
        (w347473 T h.valid)]
      (w679634 T h.valid).boundary.length).boundary
      = [w302673.w850510
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary)
        (w347473 T h.valid)] :=
    w562625 (w679634 T h.valid) hft
      [w302673.w850510
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary)
        (w347473 T h.valid)]
  have w631905 : w187242 (w679634 T h.valid)
      (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary) hft
      [w302673.w850510
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary)
        (w347473 T h.valid)]
      (w679634 T h.valid).boundary.length
      = ((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
          (w679634 T h.valid).scheme (w679634 T h.valid).w011900
          (w830995 T h.valid)).w430183
        [w302673.w850510
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary)
          (w347473 T h.valid)] :=
    w114516
      (w835230 (w679634 T h.valid) hft
        [w302673.w850510
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary)
          (w347473 T h.valid)]
        (w679634 T h.valid).boundary.length)
      ((w197187 (w679634 T h.valid) w499306 w116253 hft w387345
        [w302673.w850510
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary)
          (w347473 T h.valid)]
        (w679634 T h.valid).boundary.length).trans w425587)
      ((w563180 (w679634 T h.valid) w116253 hft
        [w302673.w850510
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary)
          (w347473 T h.valid)]
        (w679634 T h.valid).boundary.length).trans w098827.symm)
      w994197
  have hV₂ : ((((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
        (w679634 T h.valid).scheme (w679634 T h.valid).w011900
        (w830995 T h.valid)).w430183
      [w302673.w850510
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary)
        (w347473 T h.valid)])).v225906 := by
    rw [← w631905]
    exact hVc
  have hcmp : AlgebraicGeometry.LocallyOfFiniteType (w830995 T h.valid ≫ T.w011900) := by
    rw [← w020139 T h.valid]
    exact w384888
  have w862945 : w636910 T.base T.w011900 T.ideal 1
      (AlgebraicGeometry.Scheme.Hom.ker e) := by
    have hx := hadm
    rw [w098827] at hx
    exact hx
  have w036682 := w636910.w473350 T.w011900 w862945
    (w830995 T h.valid) (w682550.w184112 T h.valid)
  have hA1 : ∀ m : ℕ, m = 1 →
      @w636910 T.base _ (w679634 T h.valid).scheme
        (w679634 T h.valid).w011900 w384888
        (T.ideal.comap (w830995 T h.valid)) m
        ((AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)) := by
    rintro m rfl
    exact @w381562 T.base _ (w679634 T h.valid).scheme
      (w830995 T h.valid ≫ T.w011900) (w679634 T h.valid).w011900 hcmp w384888
      (T.ideal.comap (w830995 T h.valid)) (T.ideal.comap (w830995 T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)) 1
      (w020139 T h.valid).symm rfl rfl w036682
  have hbase := w180780.w759994 w254445 P T h
  have w040971 : ∀ m : ℕ, (w679634 T h.valid).mult = m →
      w636910 (w679634 T h.valid).base
        ((w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary).proj
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary).length ≫
          (w679634 T h.valid).w011900)
        ((w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary).ideal
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary).length) m
        (w302673.w850510
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary)
          (w347473 T h.valid)) := by
    rintro m rfl
    exact w449485 w254445 (w679634 T h.valid) w338921 w150431
      (w347473 T h.valid) hbase
      (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary)
      (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary).length le_rfl
  have hA2 : ∀ m : ℕ, m = 1 →
      @w636910 T.base _ (w679634 T h.valid).scheme
        (w679634 T h.valid).w011900 w384888
        (T.ideal.comap (w830995 T h.valid)) m
        (w302673.w850510
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary)
          (w347473 T h.valid)) := by
    rintro m rfl
    exact @w381562 T.base _ (w679634 T h.valid).scheme
      ((w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary).proj
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary).length ≫
        (w679634 T h.valid).w011900)
      (w679634 T h.valid).w011900 hft w384888
      ((w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary).ideal
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary).length)
      (T.ideal.comap (w830995 T h.valid))
      (w302673.w850510
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary)
        (w347473 T h.valid))
      (w302673.w850510
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary)
        (w347473 T h.valid)) 1
      (w412484 (w679634 T h.valid))
      ((w304653 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary).length).trans
        w425587)
      rfl (w040971 1 w116253)
  have w249589 : P ((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
      (w679634 T h.valid).scheme (w679634 T h.valid).w011900
      (w830995 T h.valid)).dim :=
    hmono _ _ (w254445.w604523 T h.valid) h.w644766
  have w382930 : ∀ x : ↥(((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
      (w679634 T h.valid).scheme (w679634 T h.valid).w011900
      (w830995 T h.valid)).scheme),
      w900427 (((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
        (w679634 T h.valid).scheme (w679634 T h.valid).w011900
        (w830995 T h.valid)).ideal) x ≤
      (((((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
        (w679634 T h.valid).scheme (w679634 T h.valid).w011900
        (w830995 T h.valid)).mult) : ℕ) : ℕ∞) := by
    intro x
    show w900427 (T.ideal.comap (w830995 T h.valid)) x ≤ ((T.mult : ℕ) : ℕ∞)
    rw [w682443 T.base T.w011900 (w830995 T h.valid) T.ideal x]
    exact h.w916535 _
  have w858533 : (((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
      (w679634 T h.valid).scheme (w679634 T h.valid).w011900
      (w830995 T h.valid)).mult) = 1 := w098827
  have w803916 : (((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
      (w679634 T h.valid).scheme (w679634 T h.valid).w011900
      (w830995 T h.valid)).boundary)
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid)] := rfl
  have w177033 := w062658 w660186 P hmono (A 0) B (hspec 0)
    ((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
      (w679634 T h.valid).scheme (w679634 T h.valid).w011900 (w830995 T h.valid))
    hpb.1 w249589 w382930 w858533
    ((AlgebraicGeometry.Scheme.Hom.ker e).comap (w830995 T h.valid))
    (w302673.w850510
      (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
        (w679634 T h.valid).mult (w679634 T h.valid).boundary)
      (w347473 T h.valid))
    w803916 w641463 hV₂ (hA1 T.mult w098827) (hA2 T.mult w098827)
  have w214820 : (w381094 T h.valid hinv (w266125.w026138 A T)).v751272.v472058
      (A 0 (w187242 (w679634 T h.valid)
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary) hft
        [w302673.w850510
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary)
          (w347473 T h.valid)]
        (w679634 T h.valid).boundary.length)).tow129261 := by
    rw [heq]
    refine w129261.v472058.trans
      (w511608 (w679634 T h.valid).w011900
        (w679634 T h.valid).ideal (w679634 T h.valid).mult
        (w679634 T h.valid).boundary
        ((w389887.w572565 (A 0 (w187242 (w679634 T h.valid)
            (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
              (w679634 T h.valid).mult (w679634 T h.valid).boundary) hft
            [w302673.w850510
              (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
                (w679634 T h.valid).mult (w679634 T h.valid).boundary)
              (w347473 T h.valid)]
            (w679634 T h.valid).boundary.length)).tow129261).w796055
          ((w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
              (w679634 T h.valid).mult (w679634 T h.valid).boundary).proj
            (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
              (w679634 T h.valid).mult (w679634 T h.valid).boundary).length ≫
            (w679634 T h.valid).w011900)
          ((w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
              (w679634 T h.valid).mult (w679634 T h.valid).boundary).ideal
            (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
              (w679634 T h.valid).mult (w679634 T h.valid).boundary).length)
          (w679634 T h.valid).mult
          ((w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
              (w679634 T h.valid).mult (w679634 T h.valid).boundary).boundary
            (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
              (w679634 T h.valid).mult (w679634 T h.valid).boundary).length) w062960)
        hinv) ?_
    exact w389887.w978116 _
  have w678155 : HEq ((A 0 (w187242 (w679634 T h.valid)
        (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary) hft
        [w302673.w850510
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary)
          (w347473 T h.valid)]
        (w679634 T h.valid).boundary.length)).tow129261)
      ((A 0 (((T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).w140027
          (w679634 T h.valid).scheme (w679634 T h.valid).w011900
          (w830995 T h.valid)).w430183
        [w302673.w850510
          (w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
            (w679634 T h.valid).mult (w679634 T h.valid).boundary)
          (w347473 T h.valid)])).tow129261) := by
    rw [w631905]
  have hcast := eq_of_heq w678155
  rw [hcast] at w214820
  exact hpb.2.w548173 (w177033.trans w214820.symm)

theorem w043958
    (w254445 : w309387.{u}) (w660186 : w938805.w223084.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T)
    (w700477 : T.boundary = []) (w098827 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w636910 T.base T.w011900 T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).v225906) :
    w095652 (w830995 T h.valid)
      (w381094 T h.valid hinv (w266125.w026138 A T)).v751272
      (A 0 (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e])).tow129261 := by
  have w773264 : (w679634 T h.valid).boundary = [] :=
    (w921536 T h.valid).trans
      ((congrArg
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (w830995 T h.valid)))
          w700477).trans List.map_nil)
  have w390537 : (w679634 T h.valid).boundary.length = 0 := congrArg List.length w773264
  have hs : w180780.w329585 T h.valid hinv A
      = w819959 (w679634 T h.valid).w011900 (w679634 T h.valid).ideal
          (w679634 T h.valid).mult (w679634 T h.valid).boundary := by
    show w302673.w080757 hinv T (w266125.w026138 A T)
        (w679634 T h.valid) ((w679634 T h.valid).boundary.length) = _
    rw [w390537]
    exact w065790 hinv T (w266125.w026138 A T) _
  obtain ⟨hft, hVc, _, w062960, heq, _⟩ :=
    w180780.w472380 w254445 hinv P hmono A B hspec T h
  exact w763328 w254445 w660186 hinv P hmono A B hspec T h w700477 w098827
    e hadm hV (w180780.w329585 T h.valid hinv A) hs hft hVc w062960 heq

theorem w451948
    (w254445 : w309387.{u}) (w660186 : w938805.w223084.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T)
    (w700477 : T.boundary = []) (w098827 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (w003287 : ∀ x : ↥T.scheme, x ∈ (AlgebraicGeometry.Scheme.Hom.ker e).support →
      ∃ (U : T.scheme.Opens) (n : ℕ) (c : w624375 T.w011900 U n) (j : Fin n),
        x ∈ U ∧ w360251 (AlgebraicGeometry.Scheme.Hom.ker e) U =
          c.w230504 ({j} : Finset (Fin n)))
    (hle : AlgebraicGeometry.Scheme.Hom.ker e ≤ T.ideal)
    (hV : (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).v225906) :
    w095652 (w830995 T h.valid)
      (w381094 T h.valid hinv (w266125.w026138 A T)).v751272
      (A 0 (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e])).tow129261 := by
  have := h.valid.w921582
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine w043958 w254445 w660186 hinv P hmono A B hspec T h w700477
    w098827 e ?_ hV
  intro w802916
  have : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := w802916
  rw [w098827]
  exact w591520 T.w011900 T.ideal
    (AlgebraicGeometry.Scheme.Hom.ker e) w003287 hle

theorem w857629
    (w254445 : w309387.{u}) (w660186 : w938805.w223084.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T)
    (w700477 : T.boundary = []) (w098827 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (w157548 : w208929 T.w011900 (AlgebraicGeometry.Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (w513829 : T.ideal = w896909 e J)
    (hV : (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e]).v225906) :
    w095652 (w830995 T h.valid)
      (w381094 T h.valid hinv (w266125.w026138 A T)).v751272
      (A 0 (T.w430183 [AlgebraicGeometry.Scheme.Hom.ker e])).tow129261 := by
  have := h.valid.w921582
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine w451948 w254445 w660186 hinv P hmono A B hspec T h w700477 w098827
    e ?_ ?_ hV
  · intro x hx
    exact w087100 T.w011900
      (AlgebraicGeometry.Scheme.Hom.ker e) w157548 x hx
  · rw [w513829, w630929]
    intro U
    exact AlgebraicGeometry.Scheme.Hom.le_ker_comp ..

end w461099

end w947660

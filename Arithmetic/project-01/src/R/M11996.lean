import Mathlib
import R.M25534
import R.M66304
import R.M09965
import R.M97060
import R.M29553
import R.M80962
import R.M10459
import R.M23363
import R.M91027
import R.M28420
import R.M91976
import R.M17238
import R.M96559
import R.M47130
import R.M88987
import R.M04054
import R.M49967
import R.M47355
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w476542 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    w185976 (J.comap e.hom) n = ⇑e.hom ⁻¹' w185976 J n :=
  w067517 e J n

namespace w389887

def v412612 {X : Scheme.{u}} (d : w389887 X) (i : ℕ) (D : X.IdealSheafData) :
    (d.obj i).IdealSheafData :=
  Nat.rec (motive := fun j => (d.obj j).IdealSheafData) (D.comap d.isoZero.hom)
    (fun j J => w138317 (d.map j) (d.center j) J) i

@[simp] theorem w173812 {X : Scheme.{u}} (d : w389887 X) (D : X.IdealSheafData) :
    d.v412612 0 D = D.comap d.isoZero.hom := rfl

@[simp] theorem w487520 {X : Scheme.{u}} (d : w389887 X) (i : ℕ)
    (D : X.IdealSheafData) :
    d.v412612 (i + 1) D = w138317 (d.map i) (d.center i) (d.v412612 i D) := rfl

theorem w681135 {X : Scheme.{u}} (d : w389887 X) (D : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.w512112 (D :: L) i = d.v412612 i D :: d.w512112 L i := by
  induction i with
  | zero => simp [w389887.w388749]
  | succ i ih => simp [w389887.w107889, ih]

theorem w455864 {X : Scheme.{u}} (d : w389887 X)
    (L₁ L₂ : List X.IdealSheafData) (i : ℕ) :
    d.w512112 (L₁ ++ L₂) i = L₁.map (d.v412612 i) ++ d.w512112 L₂ i := by
  induction L₁ with
  | nil => simp
  | cons D L ih => simp [w389887.w681135, ih]

end w389887

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

private theorem w483679 {Y Y' : Scheme.{u}} (π : Y' ⟶ Y)
    (J : Y.IdealSheafData) (h : w718279 π J) : w700544 (w642662 π J) := h.1

private theorem w835466 (s : w519411 p I m E) :
    ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      w642662 (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      w642662 (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) → A = B := by
  intro i hi A B hA hB
  exact ((w483679 (s.map i) (s.center i) (s.w422292 i hi)).pow
    m).w345241 (hA.trans hB.symm)

theorem w842932 (s : w519411 p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.w152738 I m i = s.ideal i :=
  (s.w496238 (w835466 s) i hi).1

theorem w292729 (s : w519411 p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.w512112 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      simp [w389887.w388749, s.boundary_zero]
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      rw [w389887.w107889, ih (le_of_lt hj), s.w014886 j hj]

end w519411

private theorem w456016 (n : ℕ) :
    ∀ s : ℕ, s ≠ 0 → List.foldr Nat.lcm 1 (List.range' s n) ≠ 0 := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
      intro s hs
      have hr : List.range' s (n + 1) 1 = s :: List.range' (s + 1) n 1 := rfl
      rw [hr, List.foldr_cons]
      exact Nat.lcm_ne_zero hs (ih (s + 1) (by omega))

theorem w653332 (m : ℕ) : 1 ≤ w827359 m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have h1 : m ≤ 1 := by omega
    exact le_of_eq (w556206 h1).symm
  · have hl : w495496 m ≠ 0 := by
      rw [w768143]
      exact w456016 m 1 one_ne_zero
    have hm : m - 1 ≠ 0 := by omega
    have w713276 : w827359 m ≠ 0 := by
      rw [w727360 h]
      exact Nat.mul_ne_zero hm hl
    omega

namespace w134973

def w674287 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900)) :
    (s.obj s.length).IdealSheafData :=
  haveI := hft
  w460834 S.base (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult

theorem w736841 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900)) :
    w674287 S s hft =
      haveI := hft
      w460834 S.base (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult :=
  rfl

abbrev w850615 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : Type (u + 1) :=
  w570236 (s.proj s.length ≫ S.w011900) (w674287 S s hft) (w827359 S.mult)
    (extra ++ (s.boundary s.length).drop keep)

private theorem w863898 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    w850615 S s hft extra keep = (w461099.w187242 S s hft extra keep).v623521 :=
  rfl

theorem w046604 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (w461099.w187242 S s hft extra keep).w011900 = s.proj s.length ≫ S.w011900 :=
  w461099.w273132 S s hft extra keep

theorem w722761 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (w461099.w187242 S s hft extra keep).ideal = w674287 S s hft :=
  rfl

theorem w331085 (w254445 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) :
    ∀ x : ↥(s.obj s.length), w900427 (s.ideal s.length) x ≤ (S.mult : ℕ∞) := by
  have h := w254445.w192199 S hV hO s.w134221 s.length
    (le_of_eq (w519411.w610928 s).symm)
  intro x
  exact h x

theorem w562820 (w254445 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (w713276 : (w185976 (s.ideal s.length) S.mult).Nonempty) :
    w196291 (s.ideal s.length) S.mult :=
  ⟨(w152092 _ _).2 (w331085 w254445 S hV hO s), w713276⟩

theorem w206861 (w254445 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (w461099.w187242 S s hft extra keep).v225906) :
    (w461099.w187242 S s hft extra keep).w498137 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900) := by
    have h := hVc.smooth
    rwa [w461099.w273132 S s hft extra keep] at h
  have w269483 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900) := hft
  have key : ∀ y : ↥(s.obj s.length),
      w900427 (w674287 S s hft) y ≤ ((w827359 S.mult : ℕ) : ℕ∞) := by
    by_cases hempty : w185976 (s.ideal s.length) S.mult = ∅
    · have w797189 : w674287 S s hft = ⊤ :=
        w348693 S.base (s.proj s.length ≫ S.w011900)
          (s.ideal s.length) hm hempty
      intro y
      rw [w797189, w915864]
      exact zero_le
    · have w713276 : (w185976 (s.ideal s.length) S.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hempty
      have hmax : w196291 (s.ideal s.length) S.mult :=
        w562820 w254445 S hV hO s w713276
      have htune := w254445.w953772.w290880 S.base (s.obj s.length)
        (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult hm hmax
        (w827359 S.mult) (w653332 S.mult)
      have heq : w674287 S s hft =
          w392226 S.base (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult
            (w827359 S.mult) :=
        w338057 S.base (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult
      intro y
      rw [heq]
      exact (w152092 _ _).1 htune.2 y
  intro x
  rw [w722761 S s hft extra keep, w461099.w218998 S s hft extra keep]
  exact key x

private theorem w658047 {X : Scheme.{u}} (n : ℕ) :
    (⊤ : X.IdealSheafData) ^ n = ⊤ := by
  have h1 : (1 : X.IdealSheafData) = ⊤ := by simp
  rw [← h1, one_pow]

theorem w654306 (w254445 : w309387.{u}) (S : w933046.{u}) (hV : S.v225906)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (w461099.w187242 S s hft extra keep).v225906) :
    (w461099.w187242 S s hft extra keep).w634298 hVc.w921582 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900) := by
    have h := hVc.smooth
    rwa [w461099.w273132 S s hft extra keep] at h
  have w269483 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900) := hft
  have key : w308203 S.base (s.proj s.length ≫ S.w011900) (w674287 S s hft)
      (w827359 S.mult) := by
    rcases Nat.lt_or_ge S.mult 2 with hlt | w112245
    · have h1 : w827359 S.mult = 1 := w556206 (by omega)
      rw [h1]
      exact w324803 S.base (s.proj s.length ≫ S.w011900) (w674287 S s hft)
    · rcases Set.eq_empty_or_nonempty (w185976 (s.ideal s.length) S.mult) with hempty | w713276
      · have htop : w674287 S s hft = ⊤ :=
          w348693 S.base (s.proj s.length ≫ S.w011900)
            (s.ideal s.length) hm hempty
        rw [htop]
        refine w238461 S.base (s.proj s.length ≫ S.w011900) ?_
        intro i _
        rw [w658047]
        exact le_top
      · have hmax : w196291 (s.ideal s.length) S.mult :=
          w562820 w254445 S hV hO s w713276
        have w354342 : w827359 S.mult = (S.mult - 1) * w495496 S.mult := w727360 w112245
        have w376869 := w254445.w953772.w084917
        unfold w947660.w146369 at w376869
        have w795835 := w376869 S.base (s.obj s.length) (s.proj s.length ≫ S.w011900)
          (s.ideal s.length) S.mult hm hmax (S.mult - 1) le_rfl
        have w181343 : w674287 S s hft =
            w392226 S.base (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult
              ((S.mult - 1) * w495496 S.mult) := by
          rw [← w354342]
          exact w338057 S.base (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult
        refine w238461 S.base (s.proj s.length ≫ S.w011900) ?_
        intro i hi
        rw [w354342] at hi
        rw [w181343, w354342]
        exact w795835 i hi
  exact key

theorem w718074 (w254445 : w309387.{u}) (P : ℕ → Prop) (j : ℕ)
    (A B : w015599.{u}) (hspec : w883508 P j A B)
    (S : w933046.{u}) (hV : S.v225906) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hP : P (w461099.w187242 S s hft extra keep).dim)
    (hVc : (w461099.w187242 S s hft extra keep).v225906)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hempty : w185976 (s.ideal s.length) S.mult = ∅) :
    (A (w461099.w187242 S s hft extra keep)).tow129261.length = 0 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900) := by
    have h := hVc.smooth
    rwa [w461099.w273132 S s hft extra keep] at h
  have w269483 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900) := hft
  have w797189 : w674287 S s hft = ⊤ :=
    w348693 S.base (s.proj s.length ≫ S.w011900)
      (s.ideal s.length) hm hempty
  have w246939 : j < (w461099.w187242 S s hft extra keep).boundary.length := by
    rw [w461099.w007961 S s hft extra keep]
    exact hj
  have h1 : (w461099.w187242 S s hft extra keep).ideal = ⊤ := by
    rw [w722761 S s hft extra keep]
    exact w797189
  have hcs : w185976 (w461099.w187242 S s hft extra keep).ideal
      (w461099.w187242 S s hft extra keep).mult = ∅ := by
    rw [h1, w461099.w218998 S s hft extra keep]
    exact w891125 _ (w653332 S.mult)
  exact hspec.w695761 _ hVc hP
    (w206861 w254445 S hV hm hO s hft extra keep hVc)
    (w654306 w254445 S hV hm hO s hft extra keep hVc) w246939 hcs

private theorem w321446 (w254445 : w309387.{u}) {k : Type u}
    [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : w389887 X} (w062960 : d.w817765 p I m E)
    (D : X.IdealSheafData) (hD : w185976 I m ∩ (D.support : Set ↥X) = ∅) :
    ∀ i, i ≤ d.length →
      w185976 (d.w152738 I m i) m ∩ ((d.v412612 i D).support : Set ↥(d.obj i)) = ∅ := by
  intro i
  induction i with
  | zero =>
      intro _
      have hsupp : ((D.comap d.isoZero.hom).support : Set ↥(d.obj 0)) =
          ⇑d.isoZero.hom ⁻¹' (D.support : Set ↥X) := by
        rw [Scheme.IdealSheafData.support_comap]; rfl
      rw [w389887.w987355, w389887.w173812, w476542,
        hsupp, ← Set.preimage_inter, hD, Set.preimage_empty]
  | succ i ih =>
      intro hi
      have hilt : i < d.length := hi
      have w680186 := ih (le_of_lt hilt)
      apply Set.eq_empty_of_subset_empty
      rintro x ⟨hx1, hx2⟩
      have heq := w389887.w212573 d I m i (w062960.w133838 i hilt)
      have hsub := w254445.w083265 (d.map i) (d.center i) (d.w422292 i hilt)
        (d.w152738 I m i) (d.w152738 I m (i + 1)) m heq (w062960.w425098 i hilt)
      rw [w389887.w487520] at hx2
      have hmem : ⇑(d.map i) x ∈
          w185976 (d.w152738 I m i) m ∩ ((d.v412612 i D).support : Set ↥(d.obj i)) :=
        ⟨hsub hx1,
          w746250 (d.map i) (d.center i) (d.v412612 i D) hx2⟩
      rw [w680186] at hmem
      simp at hmem

private theorem w525038 (w254445 : w309387.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {L₁ L₃ : List X.IdealSheafData} (L₂ : List X.IdealSheafData) {d : w389887 X}
    (w062960 : d.w817765 p I m (L₁ ++ L₃))
    (hsep : ∀ D ∈ L₂, w185976 I m ∩ (D.support : Set ↥X) = ∅) :
    d.w817765 p I m (L₂ ++ L₃) := by
  refine ⟨w062960.w133838, w062960.w425098, w062960.w402044, ?_⟩
  intro i hi
  have h1 := w062960.w164846 i hi
  rw [w389887.w455864] at h1
  rw [w389887.w455864]
  refine w537593.w105388 (w537593.w657660 h1) ?_
  intro D hD
  obtain ⟨w109557, hD0, w404953⟩ := List.mem_map.mp hD
  subst w404953
  have hdis := w321446 w254445 w062960 w109557 (hsep w109557 hD0) i (le_of_lt hi)
  apply Set.eq_empty_of_subset_empty
  rintro x ⟨hx1, hx2⟩
  have hx3 : x ∈ w185976 (d.w152738 I m i) m := w062960.w425098 i hi hx2
  have hmem : x ∈ w185976 (d.w152738 I m i) m ∩
      ((d.v412612 i w109557).support : Set ↥(d.obj i)) := ⟨hx3, hx1⟩
  rw [hdis] at hmem
  simp at hmem

private theorem w379441 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d : w389887 X) (hd : d.length = 0) :
    d.w817765 p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro i hi
  all_goals rw [hd] at hi
  all_goals exact absurd hi (Nat.not_lt_zero i)

private theorem w492225 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {n : ℕ}
    {E : List X.IdealSheafData} (t : w570236 p J n E)
    (I : X.IdealSheafData) (m n' : ℕ) (hlen : t.tow129261.length = 0)
    (hempty : w185976 I m = ∅) (w513829 : J = ⊤) (hn1 : 1 ≤ n') :
    ∀ i ≤ t.tow129261.length,
      w185976 ((w389887.w572565 t.tow129261).w152738 I m i) m =
        w185976 (t.ideal i) n' := by
  have w606074 : w185976 J n' = ∅ := by
    rw [w513829]
    exact w891125 n' hn1
  intro i hi
  rw [hlen, Nat.le_zero] at hi
  subst hi
  have h1 : w185976 ((w389887.w572565 t.tow129261).w152738 I m 0) m = ∅ := by
    rw [w389887.w987355, w476542, hempty, Set.preimage_empty]
  have h2 : w185976 (t.ideal 0) n' = ∅ := by
    rw [t.w263128, w476542, w606074, Set.preimage_empty]
  exact h1.trans h2.symm

private theorem w986482 (w254445 : w309387.{u}) {k : Type u} [Field k]
    [CharZero k] [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : w196291 I m)
    (L₁ L₂ L₃ E₀ : List X.IdealSheafData) (w636585 : L₂ ++ L₃ = E₀)
    (hsep : ∀ D ∈ L₂, w185976 I m ∩ (D.support : Set ↥X) = ∅)
    (t : w570236 p (w460834 k p I m) (w827359 m) (L₁ ++ L₃)) :
    ∃ w276816 : (w389887.w572565 t.tow129261).w817765 p I m E₀,
      ∀ i ≤ t.tow129261.length,
        w185976 ((w389887.w572565 t.tow129261).w152738 I m i) m =
          w185976 (t.ideal i) (w827359 m) := by
  subst w636585
  have w607438 := w254445.w953772.w677282 k X p I m hm hmax (L₁ ++ L₃)
    (w389887.w572565 t.tow129261)
  have w495210 : (w389887.w572565 t.tow129261).w817765 p (w460834 k p I m) (w827359 m)
      (L₁ ++ L₃) := (w519411.w673309 t).w832926
  have w465171 : (w389887.w572565 t.tow129261).w817765 p I m (L₁ ++ L₃) := w607438.1.mpr w495210
  refine ⟨w525038 w254445 L₂ w465171 hsep, ?_⟩
  intro i hi
  have h2 := w607438.2.1 w465171 i (by rw [w389887.w196063]; exact hi)
  have h3 : (w389887.w572565 t.tow129261).w152738 (w460834 k p I m) (w827359 m) i =
      t.ideal i :=
    w519411.w512469 (w519411.w673309 t) i
      (by rw [w519411.w661809]; exact hi)
  exact h2.symm.trans (congrArg (fun Z => w185976 Z (w827359 m)) h3)

theorem w063499 (w254445 : w309387.{u}) (hinv : w863653.{u})
    (T : w933046.{u}) (P : ℕ → Prop) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (j : ℕ) (hspec : w883508 P j (A j) B)
    (rc : (S' : w933046.{u}) → S'.dim ≤ T.dim → ℕ → S'.v623521)
    (hrc : ∀ (S' : w933046.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (S : w933046.{u}) (hV : S.v225906) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (hdim : (w461099.w187242 S s hft extra keep).dim ≤ T.dim)
    (hP : P (w461099.w187242 S s hft extra keep).dim)
    (hVc : (w461099.w187242 S s hft extra keep).v225906)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ D ∈ (s.boundary s.length).take keep,
      w185976 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅) :
    ∃ w062960 :
        (w389887.w572565
            (A j (w461099.w187242 S s hft extra keep)).tow129261).w817765
          (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult (s.boundary s.length),
      w302673.w562648 hinv T rc S s extra keep j =
          s.v986445
            ((w389887.w572565
                (A j (w461099.w187242 S s hft extra keep)).tow129261).w796055
              (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult
              (s.boundary s.length) w062960) hinv ∧
        ∀ i ≤ (A j (w461099.w187242 S s hft extra keep)).tow129261.length,
          w185976
              ((w389887.w572565
                  (A j (w461099.w187242 S s hft extra keep)).tow129261).w152738
                (s.ideal s.length) S.mult i) S.mult =
            w185976 ((A j (w461099.w187242 S s hft extra keep)).ideal i)
              (w827359 S.mult) := by
  have w645851 : w302673.w562648 hinv T rc S s extra keep j =
      w302673.w016151 hinv s
        (w389887.w572565 (A j (w461099.w187242 S s hft extra keep)).tow129261) := by
    rw [w461099.w960554 hinv T rc S s extra keep j hft hdim,
      hrc (w461099.w187242 S s hft extra keep) hdim j]
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900) := by
    have h := hVc.smooth
    rwa [w461099.w273132 S s hft extra keep] at h
  have w269483 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900) := hft
  by_cases hempty : w185976 (s.ideal s.length) S.mult = ∅
  · have hlen : (A j (w461099.w187242 S s hft extra keep)).tow129261.length = 0 :=
      w718074 w254445 P j (A j) B hspec S hV hm hO s hft extra keep hP hVc hj hempty
    have w834774 : (w461099.w187242 S s hft extra keep).ideal = ⊤ := by
      rw [w722761 S s hft extra keep]
      exact w348693 S.base (s.proj s.length ≫ S.w011900)
        (s.ideal s.length) hm hempty
    have w062960 : (w389887.w572565
        (A j (w461099.w187242 S s hft extra keep)).tow129261).w817765
        (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult (s.boundary s.length) :=
      w379441 (s.proj s.length ≫ S.w011900) (s.ideal s.length)
        S.mult (s.boundary s.length) _ ((w389887.w196063 _).trans hlen)
    exact ⟨w062960, w645851.trans (w461099.w598947 hinv s _ w062960),
      w492225
        (A j (w461099.w187242 S s hft extra keep))
        (s.ideal s.length) S.mult (w827359 S.mult) hlen hempty w834774
        (w653332 S.mult)⟩
  · have w713276 : (w185976 (s.ideal s.length) S.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hmax : w196291 (s.ideal s.length) S.mult :=
      w562820 w254445 S hV hO s w713276
    obtain ⟨w062960, hcos⟩ := w986482 w254445 (s.proj s.length ≫ S.w011900)
      (s.ideal s.length) S.mult hm hmax extra ((s.boundary s.length).take keep)
      ((s.boundary s.length).drop keep) (s.boundary s.length)
      (List.take_append_drop keep (s.boundary s.length)) hsep
      (A j (w461099.w187242 S s hft extra keep))
    exact ⟨w062960, w645851.trans (w461099.w598947 hinv s _ w062960), hcos⟩

end w134973

end w947660

end

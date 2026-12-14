import Mathlib
import R.M25534
import R.M29553
import R.M91027
import R.M44920
import R.M37445
import R.M24460
import R.M42939
import R.M20838
import R.M63390
import R.M81686
import R.M00128
import R.M29715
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

def w153310 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) : w933046.{u} :=
  @w933046.mk T.base T.instField (s.obj s.length)
    (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult (s.boundary s.length)

@[simp]
theorem w508029 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (w153310 T s).base = T.base := rfl

@[simp]
theorem w300710 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (w153310 T s).scheme = s.obj s.length := rfl

@[simp]
theorem w897942 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (w153310 T s).w011900 = s.proj s.length ≫ T.w011900 := rfl

@[simp]
theorem w408982 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (w153310 T s).ideal = s.ideal s.length := rfl

@[simp]
theorem w883662 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (w153310 T s).mult = T.mult := rfl

@[simp]
theorem w383635 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (w153310 T s).boundary = s.boundary s.length := rfl

noncomputable abbrev w091563 (hinv : w863653.{u}) (T : w933046.{u}) (n : ℕ) :
    w519411 T.w011900 T.ideal T.mult T.boundary :=
  w519411.w661455 hinv
    (w819959 T.w011900 T.ideal T.mult T.boundary) n

noncomputable abbrev w934587 (hinv : w863653.{u}) (T : w933046.{u}) : ℕ :=
  w592994 hinv T.w011900 T.ideal T.mult T.boundary

theorem w312313 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (h : w519411.w653826 s) :
    w814858 (w153310 T s).ideal (w153310 T s).mult
      (w153310 T s).boundary ≠ 0 := by
  intro h0
  have hc : w842287 (s.ideal s.length) T.mult (s.boundary s.length) = ⊤ :=
    w046162 (s.ideal s.length) T.mult (s.boundary s.length) h0
  exact h.1 hc

theorem w206090 (w012606 : w565862.{u})
    (T : w933046.{u}) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hs : w067216.w006461 (w153310 T s))
    (h : w814858 (w153310 T s).ideal (w153310 T s).mult
      (w153310 T s).boundary ≠ 0) :
    w519411.w653826 s :=
  w605880 w012606 hs h

private theorem w761369 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) (n : ℕ) (hn : s.length = n) :
    w153310 T s =
      @w933046.mk T.base T.instField (s.obj n) (s.proj n ≫ T.w011900) (s.ideal n) T.mult
        (s.boundary n) := by
  subst hn
  rfl

private theorem w241075 {k : Type u} [w238239 : Field k] {A B : Scheme.{u}}
    (hAB : A = B) (q : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData) :
    @w933046.mk k w238239 A (eqToHom hAB ≫ q) (J.comap (eqToHom hAB)) m
        (List.map (fun D => D.comap (eqToHom hAB)) E) =
      @w933046.mk k w238239 B q J m E := by
  subst hAB
  refine w933046.v116813 _ _ ?_ ?_ ?_ <;> simp

private theorem w846850 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : w863653.{u}) (s : w519411 p I m E)
    (h : ¬ w519411.w653826 s) :
    w519411.w227349 hinv s = s := by
  unfold w519411.w227349
  rw [dif_neg h]

private theorem w696421
    (w012606 : w565862.{u}) (hinv : w863653.{u}) (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hs : w067216.w006461 (w153310 T s)) :
    w067216.w006461
      (w153310 T (w519411.w227349 hinv s)) := by
  by_cases w424931 : w519411.w653826 s
  · have hlen := w519411.w052513 hinv s w424931
    have hobj := w519411.w678828 hinv s w424931
    have w547959 := w519411.w425511 hinv s w424931
    have w340201 := w519411.w328748 hinv s w424931
    have w424751 := w519411.w742549 hinv s w424931
    have w159613 := w312313 T s w424931
    have key : w153310 T (w519411.w227349 hinv s) =
        w292612 (w153310 T s) := by
      rw [w761369 T (w519411.w227349 hinv s) (s.length + 1)
          hlen, w424751, w547959, w340201]
      simp only [Category.assoc]
      exact w241075 hobj _ _ _ _
    rw [key]
    exact w791774 w012606 hs w159613
  · rw [w846850 hinv s w424931]
    exact hs

theorem w359964
    (w012606 : w565862.{u}) (hinv : w863653.{u}) (T : w933046.{u})
    (hT : w067216.w006461 T) (n : ℕ) :
    w067216.w006461 (w153310 T (w091563 hinv T n)) := by
  induction n with
  | zero =>
    have h0 : w091563 hinv T 0 =
        w819959 T.w011900 T.ideal T.mult T.boundary :=
      w519411.w704925 hinv _
    rw [h0]
    have w404670 : w153310 T (w819959 T.w011900 T.ideal T.mult T.boundary) = T := by
      rw [w761369 T (w819959 T.w011900 T.ideal T.mult T.boundary) 0
        (w099519 T.w011900 T.ideal T.mult T.boundary)]
      exact w933046.v116813 T.scheme T.mult (Category.id_comp T.w011900)
        (w304653 T.w011900 T.ideal T.mult T.boundary 0)
        (w376302 T.w011900 T.ideal T.mult T.boundary 0)
    rw [w404670]
    exact hT
  | succ n ih =>
    have w424931 : w091563 hinv T (n + 1) =
        w519411.w227349 hinv (w091563 hinv T n) :=
      w519411.w888594 hinv _ n
    rw [w424931]
    exact w696421 w012606 hinv T
      (w091563 hinv T n) ih

theorem w911441 (hinv : w863653.{u})
    (T : w933046.{u}) (n : ℕ) (hn : n < w934587 hinv T) :
    w814858 (w153310 T (w091563 hinv T n)).ideal
        (w153310 T (w091563 hinv T n)).mult
        (w153310 T (w091563 hinv T n)).boundary ≠ 0 := by
  refine w312313 T (w091563 hinv T n) ?_
  exact w541678 hinv T.w011900 T.ideal T.mult T.boundary n hn

private theorem w111103 (hinv : w863653.{u}) (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (w424931 : w519411.w653826 s) :
    w153310 T (w519411.w227349 hinv s) =
      w292612 (w153310 T s) := by
  have hlen := w519411.w052513 hinv s w424931
  have hobj := w519411.w678828 hinv s w424931
  have w547959 := w519411.w425511 hinv s w424931
  have w340201 := w519411.w328748 hinv s w424931
  have w424751 := w519411.w742549 hinv s w424931
  simp only [w153310]
  rw [hlen, w547959, w340201, w424751]
  simp only [Category.assoc]
  exact @w241075 T.base T.instField _ _ hobj _ _ _ _

private theorem w238723 (w012606 : w565862.{u})
    (hinv : w863653.{u}) (T : w933046.{u})
    (hT : w067216.w006461 T) :
    ∃ n : ℕ, w519411.w557749 hinv
      (w819959 T.w011900 T.ideal T.mult T.boundary) n := by
  by_contra hcon
  have w569359 : ∀ n : ℕ, w519411.w653826 (w091563 hinv T n) := by
    intro n
    by_contra hn
    exact hcon ⟨n, (w519411.w157929 hinv
      (w819959 T.w011900 T.ideal T.mult T.boundary) n).mpr hn⟩
  have hloc : ∀ n : ℕ, w067216.w006461
      (w153310 T (w091563 hinv T n)) :=
    fun n => w359964 w012606 hinv T hT n
  have w159613 : ∀ n : ℕ,
      w814858 (w153310 T (w091563 hinv T n)).ideal
        (w153310 T (w091563 hinv T n)).mult
        (w153310 T (w091563 hinv T n)).boundary ≠ 0 :=
    fun n => w312313 T (w091563 hinv T n) (w569359 n)
  have hmono : ∀ n : ℕ, w153310 T (w091563 hinv T (n + 1)) =
      w292612 (w153310 T (w091563 hinv T n)) := by
    intro n
    have w571671 : w091563 hinv T (n + 1) =
        w519411.w227349 hinv (w091563 hinv T n) :=
      w519411.w888594 hinv
        (w819959 T.w011900 T.ideal T.mult T.boundary) n
    rw [w571671]
    exact w111103 hinv T (w091563 hinv T n) (w569359 n)
  have hdim : ∀ n : ℕ,
      w217395 (w153310 T (w091563 hinv T n)).scheme ≤ T.dim := by
    intro n
    induction n with
    | zero =>
      have h0 : w091563 hinv T 0 = w819959 T.w011900 T.ideal T.mult T.boundary :=
        w519411.w704925 hinv
          (w819959 T.w011900 T.ideal T.mult T.boundary)
      have w890153 : (w153310 T (w091563 hinv T 0)).scheme = T.scheme := by
        rw [w300710, h0, w718341]
      exact le_of_eq (congrArg w217395 w890153)
    | succ n ih =>
      rw [hmono n]
      exact le_trans (w311525 w012606 (hloc n) (w159613 n)) ih
  have w554030 : ∀ n : ℕ,
      w087211 T.dim (w153310 T (w091563 hinv T (n + 1))) <
        w087211 T.dim (w153310 T (w091563 hinv T n)) := by
    intro n
    have h' : w814858 (w292612 (w153310 T (w091563 hinv T n))).ideal
        (w292612 (w153310 T (w091563 hinv T n))).mult
        (w292612 (w153310 T (w091563 hinv T n))).boundary ≠ 0 := by
      rw [← hmono n]
      exact w159613 (n + 1)
    rw [hmono n]
    exact w288114 w012606 (hloc n) (w159613 n) (hdim n) h'
  have main : ∀ a : Lex (ℕ × Lex (ℕ × ℕ)), Acc (· < ·) a → ∀ n : ℕ,
      w087211 T.dim (w153310 T (w091563 hinv T n)) = a → False := by
    intro a ha
    induction ha with
    | intro x hx ih =>
      intro n hn
      refine ih (w087211 T.dim
        (w153310 T (w091563 hinv T (n + 1)))) ?_ (n + 1) rfl
      rw [← hn]
      exact w554030 n
  exact main (w087211 T.dim (w153310 T (w091563 hinv T 0)))
    (wellFounded_lt.apply _) 0 rfl

theorem w765176 (w012606 : w565862.{u})
    (hinv : w863653.{u}) (T : w933046.{u})
    (hT : w067216.w006461 T) :
    w814858 (w153310 T (w091563 hinv T (w934587 hinv T))).ideal
        (w153310 T (w091563 hinv T (w934587 hinv T))).mult
        (w153310 T (w091563 hinv T (w934587 hinv T))).boundary = 0 := by
  by_contra w713276
  have w279669 := w861119 hinv T.w011900 T.ideal T.mult T.boundary
    (w238723 w012606 hinv T hT)
  have hnot := (w519411.w157929 hinv
    (w819959 T.w011900 T.ideal T.mult T.boundary) (w934587 hinv T)).mp w279669
  exact hnot (w206090 w012606 T
    (w091563 hinv T (w934587 hinv T))
    (w359964 w012606 hinv T hT
      (w934587 hinv T)) w713276)

theorem w461691 (w012606 : w565862.{u})
    (hinv : w863653.{u}) (T : w933046.{u})
    (hT : w067216.w006461 T) :
    ¬ w519411.w653826 (w091563 hinv T (w934587 hinv T)) := by
  intro h
  have h0 : w814858 (w153310 T (w091563 hinv T (w934587 hinv T))).ideal
      (w153310 T (w091563 hinv T (w934587 hinv T))).mult
      (w153310 T (w091563 hinv T (w934587 hinv T))).boundary = 0 :=
    w765176 w012606 hinv T hT
  exact w312313 T
    (w091563 hinv T (w934587 hinv T)) h h0

theorem w300766 (w012606 : w565862.{u})
    (hinv : w863653.{u}) (T : w933046.{u})
    (hT : w067216.w006461 T) :
    w519411.w557749 hinv
      (w819959 T.w011900 T.ideal T.mult T.boundary) (w934587 hinv T) := by
  refine (w519411.w157929 hinv
      (w819959 T.w011900 T.ideal T.mult T.boundary) (w934587 hinv T)).mpr ?_
  exact w461691 w012606 hinv T hT

theorem w120503 (w012606 : w565862.{u}) (hinv : w863653.{u})
    (T : w933046.{u}) (hT : w067216.w006461 T) :
    ∃ n : ℕ, w519411.w557749 hinv
      (w819959 T.w011900 T.ideal T.mult T.boundary) n :=
  ⟨w934587 hinv T, w300766 w012606 hinv T hT⟩

theorem w349664 (hinv : w863653.{u}) (T : w933046.{u}) :
    (w596037 hinv T).length = w934587 hinv T := by
  rw [w173514, w519411.w610928, w737436]

theorem w488215 (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, w067216.w006461 T →
      w185976 T.ideal T.mult = ∅ → (w596037 hinv T).length = 0 := by
  intro T hT hcs
  have w159613 : w814858 T.ideal T.mult T.boundary = 0 :=
    w803944 hT.valid hcs
  have w404670 : w153310 T (w819959 T.w011900 T.ideal T.mult T.boundary) = T := by
    rw [w761369 T (w819959 T.w011900 T.ideal T.mult T.boundary) 0
      (w099519 T.w011900 T.ideal T.mult T.boundary)]
    exact w933046.v116813 T.scheme T.mult (Category.id_comp T.w011900)
      (w304653 T.w011900 T.ideal T.mult T.boundary 0)
      (w376302 T.w011900 T.ideal T.mult T.boundary 0)
  have hns : ¬ w519411.w653826
      (w819959 T.w011900 T.ideal T.mult T.boundary) := by
    intro w424931
    have h := w312313 T
      (w819959 T.w011900 T.ideal T.mult T.boundary) w424931
    rw [w404670] at h
    exact h w159613
  have w579418 : w519411.w495850 hinv
      (w819959 T.w011900 T.ideal T.mult T.boundary) = 0 :=
    w519411.w079766 hinv
      (w819959 T.w011900 T.ideal T.mult T.boundary) hns
  rw [w349664]
  exact (w070133 hinv T.w011900 T.ideal T.mult T.boundary).trans w579418

theorem w539094 (w012606 : w565862.{u})
    (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, w067216.w006461 T →
      w570236.w814892 (w596037 hinv T) := by
  intro T hT
  have w295639 : w067216.w006461
      (w153310 T (w091563 hinv T (w934587 hinv T))) :=
    w359964 w012606 hinv T hT (w934587 hinv T)
  have w579418 := w765176 w012606 hinv T hT
  have hcs := w079985 w012606 w295639 w579418
  refine (w570236.w643998 _).mpr ?_
  rw [w173514, w519411.w709319]
  exact hcs

private theorem w347179 {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (w513829 : (J.support : Set ↥B).Nonempty) :
    ((J.comap (eqToHom h)).support : Set ↥A).Nonempty := by
  subst h
  obtain ⟨x, hx⟩ := w513829
  exact ⟨x, Scheme.IdealSheafData.w987728.mpr (by simpa using hx)⟩

theorem w151934 (w012606 : w565862.{u})
    (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (w596037 hinv T).length,
        (((w596037 hinv T).center i).support :
          Set ↥((w596037 hinv T).v482225 i)).Nonempty := by
  intro T hT i hi
  rw [w349664] at hi
  have hlen : i < w592994 hinv T.w011900 T.ideal T.mult T.boundary := hi
  have hs := w359964 w012606 hinv T hT i
  have w159613 := w911441 hinv T i hlen
  have w713276 : ((w842287 (w153310 T (w091563 hinv T i)).ideal
      (w153310 T (w091563 hinv T i)).mult
      (w153310 T (w091563 hinv T i)).boundary).support :
      Set ↥(w153310 T (w091563 hinv T i)).scheme).Nonempty := by
    rw [w927588 w012606 hs w159613]
    exact w971657 w012606 hs w159613
  have hsupp : ((w519411.w791424 (w091563 hinv T i)).support :
      Set ↥((w091563 hinv T i).obj (w091563 hinv T i).length)).Nonempty := w713276
  rw [w173514, w519411.w502449,
    w847715 hinv T.w011900 T.ideal T.mult T.boundary i hlen]
  exact w347179
    (w254890 hinv T.w011900 T.ideal T.mult T.boundary i (Nat.le_of_lt hlen))
    (w519411.w791424 (w091563 hinv T i)) hsupp

private theorem w635783 (w012606 : w565862.{u})
    (hinv : w863653.{u}) (T : w933046.{u})
    (hT : w067216.w006461 T) (i : ℕ) (hi : i < w934587 hinv T) :
    ((w519411.w791424 (w091563 hinv T i)).support :
        Set ↥((w091563 hinv T i).obj (w091563 hinv T i).length)) ⊆
      ⋃ D ∈ (w091563 hinv T i).boundary (w091563 hinv T i).length,
        ((D.support : Set ↥((w091563 hinv T i).obj (w091563 hinv T i).length))) :=
  w172066 w012606
    (w359964 w012606 hinv T hT i)
    (w911441 hinv T i hi)

theorem w022572 (w012606 : w565862.{u})
    (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (w596037 hinv T).length,
        ↑((w596037 hinv T).center i).support ⊆
          w570236.w157866 (w596037 hinv T) i := by
  intro T hT i hi
  have w999028 : i < w934587 hinv T := by
    rwa [w349664] at hi
  have w951016 := w847715 hinv T.w011900 T.ideal T.mult T.boundary i w999028
  have w700477 := w814889 hinv T.w011900 T.ideal T.mult T.boundary i (Nat.le_of_lt w999028)
  rw [w173514]
  intro x hx
  rw [w519411.w502449, w951016] at hx
  refine (w570236.w776708 _ _ _).mpr ?_
  rw [w519411.w059440, w700477]
  obtain ⟨D, hD, hxD⟩ :=
    Set.mem_iUnion₂.mp
      (w635783 w012606 hinv T hT i w999028
        (Scheme.IdealSheafData.w987728.mp hx))
  exact ⟨_, List.mem_map.mpr ⟨D, hD, rfl⟩, Scheme.IdealSheafData.w987728.mpr hxD⟩

private theorem w177539 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : w519411 p I m E) :
    w519411.w791424 d =
      w842287 (d.ideal d.length) m (d.boundary d.length) := rfl

private theorem w297964 {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (m : ℕ) (E : List Y.IdealSheafData) :
    w842287 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      (w842287 J m E).comap (eqToHom h) := by
  subst h
  simp

theorem w603636 (w944651 : w565862.{u})
    (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (w596037 hinv T).length,
        (w596037 hinv T).center i =
          w842287 ((w596037 hinv T).ideal i) T.mult
            ((w596037 hinv T).boundary i) := by
  intro T _ i hi
  rw [w349664 hinv T] at hi
  have hi' : i < w592994 hinv T.w011900 T.ideal T.mult T.boundary := hi
  have hle : i ≤ w592994 hinv T.w011900 T.ideal T.mult T.boundary := le_of_lt hi'
  have hobj := w254890 hinv T.w011900 T.ideal T.mult T.boundary i hle
  rw [w173514, w519411.w502449,
    w519411.w510445, w519411.w059440,
    w847715 hinv T.w011900 T.ideal T.mult T.boundary i hi',
    w847491 hinv T.w011900 T.ideal T.mult T.boundary i hle,
    w814889 hinv T.w011900 T.ideal T.mult T.boundary i hle,
    w177539]
  exact (w297964 hobj _ T.mult _).symm

private theorem w898591 {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (m : ℕ) (E : List B.IdealSheafData) :
    w814858 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      w814858 J m E := by
  subst h
  simp

theorem w090826 (w944651 : w565862.{u})
    (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (w596037 hinv T).length,
        w814858 ((w596037 hinv T).ideal i) T.mult
          ((w596037 hinv T).boundary i) ≠ 0 := by
  intro T _ i hi
  rw [w349664] at hi
  have hlt : i < w592994 hinv T.w011900 T.ideal T.mult T.boundary := hi
  have hle : i ≤ w592994 hinv T.w011900 T.ideal T.mult T.boundary := Nat.le_of_lt hlt
  have w159613 : w814858
      ((w519411.w661455 hinv
          (w819959 T.w011900 T.ideal T.mult T.boundary) i).ideal
        (w519411.w661455 hinv
          (w819959 T.w011900 T.ideal T.mult T.boundary) i).length) T.mult
      ((w519411.w661455 hinv
          (w819959 T.w011900 T.ideal T.mult T.boundary) i).boundary
        (w519411.w661455 hinv
          (w819959 T.w011900 T.ideal T.mult T.boundary) i).length) ≠ 0 :=
    w911441 hinv T i hlt
  have w214820 := w898591
      (w254890 hinv T.w011900 T.ideal T.mult T.boundary i hle)
      ((w519411.w661455 hinv
          (w819959 T.w011900 T.ideal T.mult T.boundary) i).ideal
        (w519411.w661455 hinv
          (w819959 T.w011900 T.ideal T.mult T.boundary) i).length) T.mult
      ((w519411.w661455 hinv
          (w819959 T.w011900 T.ideal T.mult T.boundary) i).boundary
        (w519411.w661455 hinv
          (w819959 T.w011900 T.ideal T.mult T.boundary) i).length)
  rw [w173514, w519411.w510445,
    w519411.w059440,
    w847491 hinv T.w011900 T.ideal T.mult T.boundary i hle,
    w814889 hinv T.w011900 T.ideal T.mult T.boundary i hle]
  intro h0
  exact w159613 (w214820.symm.trans h0)

private theorem w385171 {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (F : List Y.IdealSheafData) (m : ℕ)
    (w295639 : ∀ y ∈ w185976 J m, w067216.w418672 F J y)
    (x : ↥X) (hx : x ∈ w185976 (J.comap (eqToHom h)) m) :
    w067216.w418672 (List.map (fun D => D.comap (eqToHom h)) F)
      (J.comap (eqToHom h)) x := by
  subst h
  have hx' : x ∈ w185976 J m := by simpa using hx
  simpa using w295639 x hx'

theorem w288200 (w012606 : w565862.{u})
    (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i ≤ (w596037 hinv T).length,
        ∀ x ∈ w185976 ((w596037 hinv T).ideal i) T.mult,
          w067216.w418672 ((w596037 hinv T).boundary i)
            ((w596037 hinv T).ideal i) x := by
  intro T hT i hi
  have w999028 : i ≤ w592994 hinv T.w011900 T.ideal T.mult T.boundary := by
    rwa [w349664] at hi
  have w759487 := w847491 hinv T.w011900 T.ideal T.mult T.boundary i w999028
  have w700477 := w814889 hinv T.w011900 T.ideal T.mult T.boundary i w999028
  have w295639 : ∀ y ∈ w185976 ((w091563 hinv T i).ideal
        (w091563 hinv T i).length) T.mult,
      w067216.w418672
        ((w091563 hinv T i).boundary (w091563 hinv T i).length)
        ((w091563 hinv T i).ideal (w091563 hinv T i).length) y :=
    (w359964 w012606 hinv T hT i).w901108
  rw [w173514]
  intro x hx
  rw [w519411.w510445, w759487] at hx
  rw [w519411.w510445, w519411.w059440, w759487, w700477]
  refine w385171 _ _ _ T.mult ?_ x hx
  exact w295639

theorem w882441 (w012606 : w565862.{u})
    (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (w596037 hinv T).length,
        w515323 ((w596037 hinv T).v482225 i)
          (w570236.w468724 (w596037 hinv T) i)
          ((w596037 hinv T).ideal i) T.mult
          (w570236.w157866 (w596037 hinv T) i)
          ((w596037 hinv T).center i) := by
  intro T hT i hi
  exact w515323.w386966
    (w022572 w012606 hinv T hT i hi)

private theorem w620227 {n n' : ℕ} {a : w067216.v870906 n} {b : w067216.v870906 n'}
    (h : w067216.v870906.v574918 a b) : w067216.v870906.Le a b := by
  unfold w067216.v870906.Le
  exact Or.inl h

private theorem w010485 {A : Scheme.{u}} (h : A = A)
    (D : A.IdealSheafData) : D.comap (eqToHom h) = D := by
  rw [eqToHom_refl]
  simp

private theorem w534118 {A : Scheme.{u}} (h : A = A)
    (E : List A.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) E = E := by
  induction E with
  | nil => rfl
  | cons _ _ _ => simp

private theorem w767876 {A B A' B' : Scheme.{u}} (h : A = B) (h' : A' = B')
    (m : ℕ) (J : B.IdealSheafData) (E : List B.IdealSheafData)
    (J' : B'.IdealSheafData) (E' : List B'.IdealSheafData)
    (hle : w067216.v870906.Le (w067216.v233583 J m E) (w067216.v233583 J' m E')) :
    w067216.v870906.Le
      (w067216.v233583 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E))
      (w067216.v233583 (J'.comap (eqToHom h')) m
        (List.map (fun D => D.comap (eqToHom h')) E')) := by
  subst h
  subst h'
  rw [w534118 rfl E, w534118 rfl E',
    w010485 rfl J, w010485 rfl J']
  exact hle

theorem w305444 (w012606 : w565862.{u})
    (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ t : ℕ, t + 1 < (w596037 hinv T).length →
        (w067216.v233583 ((w596037 hinv T).ideal t) T.mult
            ((w596037 hinv T).boundary t)).Le
          (w067216.v233583 ((w596037 hinv T).ideal (t + 1)) T.mult
            ((w596037 hinv T).boundary (t + 1))) := by
  intro T hT t ht
  rw [w349664 hinv T] at ht
  have w038255 : t + 1 < w592994 hinv T.w011900 T.ideal T.mult T.boundary := ht
  have w846707 : t < w592994 hinv T.w011900 T.ideal T.mult T.boundary :=
    Nat.lt_of_succ_lt w038255
  have w424931 : w519411.w653826 (w091563 hinv T t) :=
    w541678 hinv T.w011900 T.ideal T.mult T.boundary t w846707
  have w453135 : w091563 hinv T (t + 1) =
      w519411.w227349 hinv (w091563 hinv T t) :=
    w519411.w888594 hinv
      (w819959 T.w011900 T.ideal T.mult T.boundary) t
  have hTop : w153310 T (w091563 hinv T (t + 1)) =
      w292612 (w153310 T (w091563 hinv T t)) := by
    rw [w453135]
    exact w111103 hinv T (w091563 hinv T t) w424931
  have hloc := w359964 w012606 hinv T hT t
  have w159613 := w911441 hinv T t w846707
  have w895078 := w911441 hinv T (t + 1) w038255
  have w359991 := w295357 w012606 hloc w159613
  rw [← hTop] at w359991
  have hlt : w067216.v870906.v574918
      (w067216.v233583 (w153310 T (w091563 hinv T t)).ideal T.mult
        (w153310 T (w091563 hinv T t)).boundary)
      (w067216.v233583 (w153310 T (w091563 hinv T (t + 1))).ideal T.mult
        (w153310 T (w091563 hinv T (t + 1))).boundary) := by
    rcases w359991 with h | h
    · exact absurd h w895078
    · exact h
  have hle := w620227 hlt
  rw [w173514,
    w519411.w510445, w519411.w510445,
    w519411.w059440, w519411.w059440,
    w847491 hinv T.w011900 T.ideal T.mult T.boundary t (Nat.le_of_lt w846707),
    w847491 hinv T.w011900 T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt w038255),
    w814889 hinv T.w011900 T.ideal T.mult T.boundary t (Nat.le_of_lt w846707),
    w814889 hinv T.w011900 T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt w038255)]
  exact w767876 _ _ T.mult _ _ _ _ hle

structure w880556 (F : w015599.{u}) : Prop where
  w752403 :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (F T).length,
        ↑((F T).center i).support ⊆ w570236.w157866 (F T) i
  cert :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (F T).length,
        w515323 ((F T).v482225 i) (w570236.w468724 (F T) i) ((F T).ideal i) T.mult
          (w570236.w157866 (F T) i) ((F T).center i)
  center_eq :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (F T).length,
        (F T).center i = w842287 ((F T).ideal i) T.mult ((F T).boundary i)
  w341953 :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (F T).length, w814858 ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  w114807 :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ t : ℕ, t + 1 < (F T).length →
        (w067216.v233583 ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (w067216.v233583 ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  w867233 :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i ≤ (F T).length,
        ∀ x ∈ w185976 ((F T).ideal i) T.mult,
          w067216.w418672 ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i < (F T).length, (((F T).center i).support : Set ↥((F T).v482225 i)).Nonempty
  w127779 :
    ∀ T : w933046.{u}, w067216.w006461 T →
      w570236.w814892 (F T)
  w695761 :
    ∀ T : w933046.{u}, w067216.w006461 T →
      w185976 T.ideal T.mult = ∅ → (F T).length = 0

theorem w555988 (w012606 : w565862.{u})
    (hinv : w863653.{u}) : w880556 (w596037 hinv) :=
  { w752403 :=
      w022572 w012606 hinv
    cert := w882441 w012606 hinv
    center_eq := w603636 w012606 hinv
    w341953 := w090826 w012606 hinv
    w114807 := w305444 w012606 hinv
    w867233 := w288200 w012606 hinv
    center_nonempty := w151934 w012606 hinv
    w127779 := w539094 w012606 hinv
    w695761 := w488215 hinv }

end w947660

end

import Mathlib
import R.M94334
import R.M66304
import R.M91027
import R.M99844
import R.M37445
import R.M88987
import R.M04054
import R.M19847
import R.M95436
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def w868407 (s : w519411 p I m E) (h : w653826 s) :
    w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  w107147 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)
    (w791424 s) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem w324064 (s : w519411 p I m E) (h : w653826 s) :
    (w868407 s h).length = 1 :=
  w251585 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem w846616 (s : w519411 p I m E) (h : w653826 s) :
    (w868407 s h).obj 0 = s.obj s.length :=
  w378011 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem w318057 (s : w519411 p I m E) (h : w653826 s) (i : ℕ) :
    (w868407 s h).obj (i + 1) = w686946 (w791424 s) :=
  w874202 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 i

@[simp]
theorem w056574 (s : w519411 p I m E) (h : w653826 s) :
    (w868407 s h).center 0 = w791424 s :=
  w132883 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem w785556 (s : w519411 p I m E) (h : w653826 s) :
    (w868407 s h).map 0 = w686946.proj (w791424 s) :=
  w025152 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem w851709 (s : w519411 p I m E) (h : w653826 s) :
    (w868407 s h).proj 1 = w686946.proj (w791424 s) :=
  w480348 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem w039477 (s : w519411 p I m E) (h : w653826 s) :
    (w868407 s h).ideal 1 =
      v224228 ((s.ideal s.length).comap (w686946.proj (w791424 s)))
        ((w791424 s).comap (w686946.proj (w791424 s))) m :=
  w772835 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem w451531 (s : w519411 p I m E) (h : w653826 s) :
    (w868407 s h).boundary 1 =
      List.map (w138317 (w686946.proj (w791424 s)) (w791424 s))
          (s.boundary s.length) ++
        [w642662 (w686946.proj (w791424 s)) (w791424 s)] :=
  w470760 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem w025362 (s : w519411 p I m E) (h : w653826 s) :
    (w868407 s h).isoZero.hom = eqToHom (w846616 s h) := by
  rfl

theorem w334044 (s : w519411 p I m E) (h : w653826 s) :
    (w868407 s h).isoZero.inv = eqToHom (w846616 s h).symm :=
  rfl

theorem w216189 (hinv : w863653.{u}) (s : w519411 p I m E)
    (h : w653826 s) :
    w227349 hinv s = s.v986445 (w868407 s h) hinv := by
  unfold w227349 w868407
  rw [dif_pos h]

theorem w052513 (hinv : w863653.{u}) (s : w519411 p I m E)
    (h : w653826 s) :
    (w227349 hinv s).length = s.length + 1 := by
  rw [w216189 hinv s h, w811290, w324064]

theorem w157929 (hinv : w863653.{u}) (s : w519411 p I m E) (n : ℕ) :
    w557749 hinv s n ↔ ¬ w653826 (w661455 hinv s n) := by
  constructor
  · intro h w424931
    have hl := w052513 hinv (w661455 hinv s n) w424931
    have h' : (w227349 hinv (w661455 hinv s n)).length
        = (w661455 hinv s n).length := h
    rw [hl] at h'
    omega
  · intro h
    show (w227349 hinv (w661455 hinv s n)).length
        = (w661455 hinv s n).length
    unfold w227349
    rw [dif_neg h]

theorem w678828 (hinv : w863653.{u}) (s : w519411 p I m E)
    (h : w653826 s) :
    (w227349 hinv s).obj (s.length + 1) = w686946 (w791424 s) := by
  have hlt : s.length < s.length + 1 := Nat.lt_succ_self s.length
  rw [w216189 hinv s h, w137267 s (w868407 s h) hinv hlt]
  have he : s.length + 1 - s.length = 0 + 1 := by omega
  rw [he, w318057 s h 0]

theorem w425511 (hinv : w863653.{u}) (s : w519411 p I m E)
    (h : w653826 s) :
    (w227349 hinv s).ideal (s.length + 1) =
      (v224228 ((s.ideal s.length).comap (w686946.proj (w791424 s)))
          ((w791424 s).comap (w686946.proj (w791424 s))) m).comap
        (eqToHom (w678828 hinv s h)) := by
  have key : ∀ d : w519411 p I m E, d = s.v986445 (w868407 s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = w686946 (w791424 s),
        d.ideal (s.length + 1) =
          (v224228 ((s.ideal s.length).comap (w686946.proj (w791424 s)))
              ((w791424 s).comap (w686946.proj (w791424 s))) m).comap (eqToHom hobj) := by
    rintro d rfl hobj
    rewrite [w956625, w522289, w039477]
    rfl
  exact key (w227349 hinv s) (w216189 hinv s h)
    (w678828 hinv s h)

private theorem w469319 (hinv : w863653.{u})
    (s : w519411 p I m E) (h : w653826 s) (d : w519411 p I m E)
    (hd : d = s.v986445 (w868407 s h) hinv)
    (e : d.obj (s.length + 1) = w686946 (w791424 s)) :
    d.boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom e))
        (List.map (w138317 (w686946.proj (w791424 s)) (w791424 s))
            (s.boundary s.length) ++
          [w642662 (w686946.proj (w791424 s)) (w791424 s)]) := by
  subst hd
  refine Eq.trans (w012705 s (w868407 s h) hinv (s.length + 1)) ?_
  refine Eq.trans (w217828 s (w868407 s h)) ?_
  exact congrArg
    (List.map (fun D : (w686946 (w791424 s)).IdealSheafData => D.comap (eqToHom e)))
    (w451531 s h)

theorem w328748 (hinv : w863653.{u}) (s : w519411 p I m E)
    (h : w653826 s) :
    (w227349 hinv s).boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom (w678828 hinv s h)))
        (List.map (w138317 (w686946.proj (w791424 s)) (w791424 s))
            (s.boundary s.length) ++
          [w642662 (w686946.proj (w791424 s)) (w791424 s)]) :=
  w469319 hinv s h (w227349 hinv s)
    (w216189 hinv s h) (w678828 hinv s h)

private theorem w583301 (s : w519411 p I m E)
    (t : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (i j : ℕ) (hi : s.length < i) (hj : i - s.length = j)
    (hobj : (s.w978381 t).obj i = t.obj j) :
    s.w742456 t i = eqToHom hobj ≫ t.proj j ≫ s.proj s.length := by
  subst hj
  exact w078420 s t hi

theorem w742549 (hinv : w863653.{u}) (s : w519411 p I m E)
    (h : w653826 s) :
    (w227349 hinv s).proj (s.length + 1) =
      eqToHom (w678828 hinv s h) ≫ w686946.proj (w791424 s) ≫ s.proj s.length := by
  have key : ∀ d : w519411 p I m E, d = s.v986445 (w868407 s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = w686946 (w791424 s),
        d.proj (s.length + 1) =
          eqToHom hobj ≫ w686946.proj (w791424 s) ≫ s.proj s.length := by
    rintro d rfl hobj
    rewrite [w361930,
      w583301 s (w868407 s h) (s.length + 1) 1 (by omega) (by omega)
        (w673772 s (w868407 s h)),
      w851709]
    rfl
  exact key (w227349 hinv s) (w216189 hinv s h)
    (w678828 hinv s h)

end w519411

section w555313

variable {k : Type u} [Field k] {X : Scheme.{u}}

def w592994 (hinv : w863653.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : ℕ :=
  sInf {n : ℕ | w519411.w557749 hinv (w819959 p I m E) n}

theorem w861119 (hinv : w863653.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (hex : ∃ n : ℕ, w519411.w557749 hinv (w819959 p I m E) n) :
    w519411.w557749 hinv (w819959 p I m E) (w592994 hinv p I m E) := by
  exact Nat.sInf_mem hex

theorem w541678 (hinv : w863653.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ) (hn : n < w592994 hinv p I m E) :
    w519411.w653826
      (w519411.w661455 hinv (w819959 p I m E) n) := by
  have hn' : n < sInf {j : ℕ | w519411.w557749 hinv (w819959 p I m E) j} := hn
  have w279669 : ¬ w519411.w557749 hinv (w819959 p I m E) n := by
    intro hmem
    have hle : sInf {j : ℕ | w519411.w557749 hinv (w819959 p I m E) j} ≤ n :=
      Nat.sInf_le hmem
    exact absurd hle (not_le.mpr hn')
  by_contra w424931
  exact w279669
    ((w519411.w157929 hinv (w819959 p I m E) n).mpr w424931)

theorem w239104 (hinv : w863653.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ)
    (w279669 : w519411.w557749 hinv (w819959 p I m E) n)
    (w424931 : ∀ j < n, w519411.w653826
      (w519411.w661455 hinv (w819959 p I m E) j)) :
    w592994 hinv p I m E = n := by
  have w713276 : ∃ j : ℕ, w519411.w557749 hinv (w819959 p I m E) j := ⟨n, w279669⟩
  have h1 : w592994 hinv p I m E ≤ n := Nat.sInf_le w279669
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have hmem : w519411.w557749 hinv (w819959 p I m E)
      (w592994 hinv p I m E) := Nat.sInf_mem w713276
  exact ((w519411.w157929 hinv _ _).mp hmem) (w424931 _ hlt)

theorem w897950 (hinv : w863653.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    w558695 hinv p I m E =
      w519411.w661455 hinv (w819959 p I m E)
        (w592994 hinv p I m E) :=
  rfl

private theorem w291025 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : w863653.{u})
    (s : w519411 p I m E) (n : ℕ) :
    (∀ j < n, w519411.w653826 (w519411.w661455 hinv s j)) →
      (w519411.w661455 hinv s n).length = s.length + n := by
  induction n with
  | zero =>
      intro _
      rw [w519411.w704925, Nat.add_zero]
  | succ n ih =>
      intro w424931
      have h2 : w519411.w653826 (w519411.w661455 hinv s n) :=
        w424931 n (Nat.lt_succ_self n)
      have h1 := ih (fun j hj => w424931 j (Nat.lt_succ_of_lt hj))
      have e1 : (w519411.w661455 hinv s (n + 1)).length
          = (w519411.w661455 hinv s n).length + 1 := by
        rw [w519411.w888594,
          w519411.w052513 hinv _ h2]
      omega

theorem w737436 (hinv : w863653.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    (w558695 hinv p I m E).length = w592994 hinv p I m E := by
  have h := w291025 hinv (w819959 p I m E)
    (w592994 hinv p I m E)
    (fun j hj => w541678 hinv p I m E j hj)
  rw [w897950, h, w099519, Nat.zero_add]

private theorem w451085 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : w863653.{u})
    (d : w519411 p I m E) (i : ℕ) (hi : i ≤ d.length) :
    (w519411.w227349 hinv d).obj i = d.obj i := by
  by_cases h : w519411.w653826 d
  · rw [w519411.w216189 hinv d h]
    exact w519411.w010241 d (w519411.w868407 d h) hinv hi
  · have hs : w519411.w227349 hinv d = d := by
      unfold w519411.w227349
      rw [dif_neg h]
    rw [hs]

private theorem w388118 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : w863653.{u})
    (d : w519411 p I m E) :
    d.length ≤ (w519411.w227349 hinv d).length := by
  by_cases h : w519411.w653826 d
  · rw [w519411.w052513 hinv d h]
    omega
  · have hs : w519411.w227349 hinv d = d := by
      unfold w519411.w227349
      rw [dif_neg h]
    exact le_of_eq (by rw [hs])

private theorem w676546 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : w863653.{u})
    (d : w519411 p I m E) (j : ℕ) :
    d.length ≤ (w519411.w661455 hinv d j).length ∧
      ∀ i ≤ d.length, (w519411.w661455 hinv d j).obj i = d.obj i := by
  induction j with
  | zero =>
      refine ⟨?_, ?_⟩
      · exact le_of_eq (by rw [w519411.w704925])
      · intro i _
        rw [w519411.w704925]
  | succ j ih =>
      refine ⟨?_, ?_⟩
      · refine le_trans ih.1 ?_
        rw [w519411.w888594]
        exact w388118 hinv (w519411.w661455 hinv d j)
      · intro i hi
        rw [w519411.w888594,
          w451085 hinv (w519411.w661455 hinv d j) i
            (le_trans hi ih.1)]
        exact ih.2 i hi

private theorem w929819 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : w863653.{u})
    (d : w519411 p I m E) (a b : ℕ) :
    w519411.w661455 hinv d (a + b) =
      w519411.w661455 hinv (w519411.w661455 hinv d a) b := by
  induction b with
  | zero => rw [Nat.add_zero, w519411.w704925]
  | succ b ih =>
      rw [← Nat.add_assoc, w519411.w888594,
        w519411.w888594, ih]

theorem w254890 (hinv : w863653.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ w592994 hinv p I m E) :
    (w558695 hinv p I m E).obj n =
      (w519411.w661455 hinv (w819959 p I m E) n).obj
        (w519411.w661455 hinv (w819959 p I m E) n).length := by
  have hlen : (w519411.w661455 hinv (w819959 p I m E) n).length = n := by
    have h := w291025 hinv (w819959 p I m E) n
      (fun j hj => w541678 hinv p I m E j (lt_of_lt_of_le hj hn))
    rw [w099519, Nat.zero_add] at h
    exact h
  rw [hlen]
  have hsplit : w592994 hinv p I m E = n + (w592994 hinv p I m E - n) := by
    omega
  rw [w897950, hsplit, w929819 hinv (w819959 p I m E) n
    (w592994 hinv p I m E - n)]
  exact (w676546 hinv
    (w519411.w661455 hinv (w819959 p I m E) n)
    (w592994 hinv p I m E - n)).2 n (le_of_eq hlen.symm)

private theorem w555672 {V W : Scheme.{u}} (h : V = W)
    (J : W.IdealSheafData) :
    (J.comap (eqToHom h)).comap (eqToHom h.symm) = J := by
  subst h
  simp

private theorem w762005 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : w863653.{u}) (s : w519411 p I m E) (j : ℕ) :
    (w519411.w661455 hinv s j).v749268
      (w519411.w661455 hinv s (j + 1)) := by
  by_cases h : w519411.w653826 (w519411.w661455 hinv s j)
  · rw [w519411.w888594,
      w519411.w216189 hinv _ h]
    exact w519411.w677216 _ _ hinv
  · have hs : w519411.w227349 hinv (w519411.w661455 hinv s j)
        = w519411.w661455 hinv s j := by
      unfold w519411.w227349
      rw [dif_neg h]
    rw [w519411.w888594, hs]
    exact w519411.v749268.v419109 _

private theorem w867433 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : w863653.{u}) (s : w519411 p I m E) {i j : ℕ} (hij : i ≤ j) :
    (w519411.w661455 hinv s i).v749268
      (w519411.w661455 hinv s j) := by
  induction j with
  | zero =>
      obtain rfl : i = 0 := Nat.le_zero.mp hij
      exact w519411.v749268.v419109 _
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact w519411.v749268.v419109 _
      · exact (ih (Nat.lt_succ_iff.mp h)).trans (w762005 hinv s n)

private theorem w151201 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (A B : w519411 p I m E) (n : ℕ) (hlen : A.length = n)
    (hpre : A.v749268 B) (hobj : B.obj n = A.obj A.length) :
    B.ideal n = (A.ideal A.length).comap (eqToHom hobj) := by
  subst hlen
  rw [hpre.ideal_eq A.length le_rfl]
  exact (w555672 (hpre.obj_eq A.length le_rfl) (B.ideal A.length)).symm

theorem w847491 (hinv : w863653.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ w592994 hinv p I m E) :
    (w558695 hinv p I m E).ideal n =
      ((w519411.w661455 hinv (w819959 p I m E) n).ideal
          (w519411.w661455 hinv (w819959 p I m E) n).length).comap
        (eqToHom (w254890 hinv p I m E n hn)) := by
  have w424931 : ∀ j < n, w519411.w653826
      (w519411.w661455 hinv (w819959 p I m E) j) :=
    fun j hj => w541678 hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (w519411.w661455 hinv (w819959 p I m E) n).length = n := by
    rw [w291025 hinv (w819959 p I m E) n w424931,
      w099519, Nat.zero_add]
  have hpre : (w519411.w661455 hinv (w819959 p I m E) n).v749268
      (w558695 hinv p I m E) := by
    rw [w897950]
    exact w867433 hinv (w819959 p I m E) hn
  exact w151201
    (w519411.w661455 hinv (w819959 p I m E) n)
    (w558695 hinv p I m E) n hlen hpre (w254890 hinv p I m E n hn)

private theorem w728936 {Y : Scheme.{u}} (q : Y = Y) (Z : Y.IdealSheafData) :
    Z.comap (eqToHom q) = Z := by
  simp

private theorem w107462 {Y : Scheme.{u}} (q : Y = Y) (L : List Y.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom q)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, w728936]

private theorem w788615 {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C) (hAC : A = C)
    (D : C.IdealSheafData) :
    (D.comap (eqToHom hBC)).comap (eqToHom hAB) = D.comap (eqToHom hAC) := by
  cases hAB
  cases hBC
  simp only [w728936]

private theorem w836627 {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C)
    (hAC : A = C) (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB))
        (List.map (fun D : C.IdealSheafData => D.comap (eqToHom hBC)) L)
      = List.map (fun D : C.IdealSheafData => D.comap (eqToHom hAC)) L := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih, w788615 hAB hBC hAC]

private theorem w328987 (hinv : w863653.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E) (h : w519411.w653826 s) (i : ℕ) (hi : i ≤ s.length)
    (ho : (w519411.w227349 hinv s).obj i = s.obj i) :
    (w519411.w227349 hinv s).boundary i =
      List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  have key : ∀ d : w519411 p I m E,
      d = s.v986445 (w519411.w868407 s h) hinv →
      ∀ ho' : d.obj i = s.obj i,
        d.boundary i = List.map (fun D => D.comap (eqToHom ho')) (s.boundary i) := by
    rintro d rfl ho'
    refine Eq.trans
      (w519411.w012705 s (w519411.w868407 s h) hinv i) ?_
    exact w519411.w383546 s (w519411.w868407 s h) hi
  exact key (w519411.w227349 hinv s)
    (w519411.w216189 hinv s h) ho

private theorem w299153 (hinv : w863653.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E) (i : ℕ) (hi : i ≤ s.length) (d : ℕ) :
    (∀ j < d, w519411.w653826 (w519411.w661455 hinv s j)) →
      ∀ ho : (w519411.w661455 hinv s d).obj i = s.obj i,
        (w519411.w661455 hinv s d).boundary i =
          List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  induction d with
  | zero =>
      intro _ ho
      exact (w107462 ho (s.boundary i)).symm
  | succ d ih =>
      intro w424931 ho
      have h2 : w519411.w653826 (w519411.w661455 hinv s d) :=
        w424931 d (Nat.lt_succ_self d)
      have hlen : (w519411.w661455 hinv s d).length = s.length + d :=
        w291025 hinv s d (fun j hj => w424931 j (Nat.lt_succ_of_lt hj))
      have hi' : i ≤ (w519411.w661455 hinv s d).length := by omega
      have w973341 : (w519411.w227349 hinv
            (w519411.w661455 hinv s d)).obj i
          = (w519411.w661455 hinv s d).obj i :=
        w451085 hinv (w519411.w661455 hinv s d) i hi'
      have w069270 : (w519411.w661455 hinv s d).obj i = s.obj i :=
        Eq.trans w973341.symm ho
      have w563147 := w328987 hinv
        (w519411.w661455 hinv s d) h2 i hi' w973341
      have w405475 := ih (fun j hj => w424931 j (Nat.lt_succ_of_lt hj)) w069270
      exact Eq.trans w563147
        (Eq.trans (congrArg (List.map (fun D => D.comap (eqToHom w973341))) w405475)
          (w836627 w973341 w069270 ho (s.boundary i)))

private theorem w948856
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d t : w519411 p I m E) (n L : ℕ) (hL : L = n)
    (hb : ∀ ho : d.obj n = t.obj n,
      d.boundary n = List.map (fun D => D.comap (eqToHom ho)) (t.boundary n))
    (H : d.obj n = t.obj L) :
    d.boundary n = List.map (fun D => D.comap (eqToHom H)) (t.boundary L) := by
  subst hL
  exact hb H

theorem w814889 (hinv : w863653.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ w592994 hinv p I m E) :
    (w558695 hinv p I m E).boundary n =
      List.map (fun D => D.comap (eqToHom (w254890 hinv p I m E n hn)))
        ((w519411.w661455 hinv (w819959 p I m E) n).boundary
          (w519411.w661455 hinv (w819959 p I m E) n).length) := by
  have w864426 : ∀ j < n, w519411.w653826
      (w519411.w661455 hinv (w819959 p I m E) j) :=
    fun j hj => w541678 hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (w519411.w661455 hinv (w819959 p I m E) n).length = n := by
    rw [w291025 hinv (w819959 p I m E) n w864426,
      w099519, Nat.zero_add]
  have h1 : n + (w592994 hinv p I m E - n) = w592994 hinv p I m E := by omega
  have hseq : w558695 hinv p I m E =
      w519411.w661455 hinv
        (w519411.w661455 hinv (w819959 p I m E) n)
        (w592994 hinv p I m E - n) := by
    have h2 : w519411.w661455 hinv (w819959 p I m E)
        (n + (w592994 hinv p I m E - n))
        = w519411.w661455 hinv
            (w519411.w661455 hinv (w819959 p I m E) n)
            (w592994 hinv p I m E - n) :=
      w929819 hinv (w819959 p I m E) n (w592994 hinv p I m E - n)
    rw [h1] at h2
    exact Eq.trans (w897950 hinv p I m E) h2
  have w778746 : ∀ j < w592994 hinv p I m E - n, w519411.w653826
      (w519411.w661455 hinv
        (w519411.w661455 hinv (w819959 p I m E) n) j) := by
    intro j hj
    have h3 : w519411.w661455 hinv
        (w519411.w661455 hinv (w819959 p I m E) n) j
        = w519411.w661455 hinv (w819959 p I m E) (n + j) :=
      (w929819 hinv (w819959 p I m E) n j).symm
    rw [h3]
    exact w541678 hinv p I m E (n + j) (by omega)
  have key : ∀ d : w519411 p I m E,
      d = w519411.w661455 hinv
            (w519411.w661455 hinv (w819959 p I m E) n)
            (w592994 hinv p I m E - n) →
      ∀ ho : d.obj n = (w519411.w661455 hinv (w819959 p I m E) n).obj n,
        d.boundary n = List.map (fun D => D.comap (eqToHom ho))
          ((w519411.w661455 hinv (w819959 p I m E) n).boundary n) := by
    rintro d rfl ho
    exact w299153 hinv
      (w519411.w661455 hinv (w819959 p I m E) n) n (by omega)
      (w592994 hinv p I m E - n) w778746 ho
  exact w948856 (w558695 hinv p I m E)
    (w519411.w661455 hinv (w819959 p I m E) n) n
    (w519411.w661455 hinv (w819959 p I m E) n).length hlen
    (key (w558695 hinv p I m E) hseq) (w254890 hinv p I m E n hn)

private theorem w803686 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (s : w519411 p I m E)
    (t : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : w863653.{u}) (i : ℕ) :
    (s.v986445 t hinv).center i = (s.w978381 t).center i :=
  rfl

private theorem w292258 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : w863653.{u})
    (d : w519411 p I m E) (i : ℕ) (hi : i < d.length)
    (e : (w519411.w227349 hinv d).obj i = d.obj i) :
    (w519411.w227349 hinv d).center i = (d.center i).comap (eqToHom e) := by
  by_cases h : w519411.w653826 d
  · have key : ∀ D : w519411 p I m E,
        D = d.v986445 (w519411.w868407 d h) hinv →
        ∀ w121947 : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom w121947) := by
      rintro D rfl w121947
      refine Eq.trans
        (w803686 d (w519411.w868407 d h) hinv i) ?_
      exact w519411.w290759 d (w519411.w868407 d h) hi
    exact key (w519411.w227349 hinv d)
      (w519411.w216189 hinv d h) e
  · have hs : w519411.w227349 hinv d = d := by
      unfold w519411.w227349
      rw [dif_neg h]
    have key : ∀ D : w519411 p I m E, D = d →
        ∀ w121947 : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom w121947) := by
      rintro D rfl w121947
      exact (w728936 w121947 _).symm
    exact key (w519411.w227349 hinv d) hs e

private theorem w551464 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : w863653.{u})
    (d : w519411 p I m E) (i : ℕ) (hi : i < d.length) (j : ℕ) :
    ∀ e : (w519411.w661455 hinv d j).obj i = d.obj i,
      (w519411.w661455 hinv d j).center i = (d.center i).comap (eqToHom e) := by
  induction j with
  | zero =>
      intro e
      exact (w728936 e (d.center i)).symm
  | succ j ih =>
      intro e
      have e2 : (w519411.w661455 hinv d j).obj i = d.obj i :=
        (w676546 hinv d j).2 i (le_of_lt hi)
      have hij : i < (w519411.w661455 hinv d j).length :=
        lt_of_lt_of_le hi (w676546 hinv d j).1
      have e1 : (w519411.w227349 hinv
            (w519411.w661455 hinv d j)).obj i
          = (w519411.w661455 hinv d j).obj i :=
        w451085 hinv (w519411.w661455 hinv d j) i (le_of_lt hij)
      refine Eq.trans
        (w292258 hinv (w519411.w661455 hinv d j) i hij e1) ?_
      rw [ih e2]
      exact w788615 e1 e2 e (d.center i)

private theorem w099812 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : w863653.{u})
    (d : w519411 p I m E) (h : w519411.w653826 d) (i : ℕ) (hi : i = d.length)
    (e : (w519411.w227349 hinv d).obj i = d.obj d.length) :
    (w519411.w227349 hinv d).center i =
      (w519411.w791424 d).comap (eqToHom e) := by
  subst hi
  have key : ∀ D : w519411 p I m E,
      D = d.v986445 (w519411.w868407 d h) hinv →
      ∀ w121947 : D.obj d.length = d.obj d.length,
        D.center d.length = (w519411.w791424 d).comap (eqToHom w121947) := by
    rintro D rfl w121947
    have hc : (d.w978381 (w519411.w868407 d h)).obj d.length
        = d.obj d.length :=
      w519411.w570400 d (w519411.w868407 d h) (le_refl d.length)
    have w694113 : (d.w978381 (w519411.w868407 d h)).obj d.length
        = (w519411.w868407 d h).obj 0 :=
      hc.trans (w519411.w846616 d h).symm
    have s1 : (d.v986445 (w519411.w868407 d h) hinv).center d.length
        = (((w519411.w868407 d h).center 0).comap
            (w519411.w868407 d h).isoZero.inv).comap (eqToHom hc) :=
      w519411.w800260 d (w519411.w868407 d h)
    have s2 : (((w519411.w868407 d h).center 0).comap
            (w519411.w868407 d h).isoZero.inv).comap (eqToHom hc)
        = (((w519411.w868407 d h).center 0).comap
            (eqToHom (w519411.w846616 d h).symm)).comap (eqToHom hc) := by
      rw [w519411.w334044]
    have w624511 : (((w519411.w868407 d h).center 0).comap
                 (eqToHom (w519411.w846616 d h).symm)).comap (eqToHom hc)
        = ((w519411.w868407 d h).center 0).comap (eqToHom w694113) :=
      w788615 hc (w519411.w846616 d h).symm w694113
        ((w519411.w868407 d h).center 0)
    have w886459 : ((w519411.w868407 d h).center 0).comap (eqToHom w694113)
        = (w519411.w791424 d).comap (eqToHom w121947) := by
      rw [w519411.w056574]
      rfl
    exact s1.trans (s2.trans (w624511.trans w886459))
  exact key (w519411.w227349 hinv d)
    (w519411.w216189 hinv d h) e

private theorem w687103 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : w863653.{u})
    (d : w519411 p I m E) (n : ℕ) (hlen : d.length = n)
    (h : w519411.w653826 d) (r : ℕ) (D : w519411 p I m E)
    (hD : D = w519411.w661455 hinv (w519411.w227349 hinv d) r)
    (w121947 : D.obj n = d.obj d.length) :
    D.center n = (w519411.w791424 d).comap (eqToHom w121947) := by
  subst hD
  have w239942 : (w519411.w227349 hinv d).length = n + 1 := by
    rw [w519411.w052513 hinv d h, hlen]
  have hn1 : n < (w519411.w227349 hinv d).length := by omega
  have e1 : (w519411.w661455 hinv
        (w519411.w227349 hinv d) r).obj n
      = (w519411.w227349 hinv d).obj n :=
    (w676546 hinv (w519411.w227349 hinv d) r).2 n
      (le_of_lt hn1)
  have w695022 : (w519411.w227349 hinv d).obj n = d.obj d.length :=
    (w451085 hinv d n (le_of_eq hlen.symm)).trans (congrArg d.obj hlen.symm)
  rw [w551464 hinv (w519411.w227349 hinv d) n hn1 r e1,
    w099812 hinv d h n hlen.symm w695022]
  exact w788615 e1 w695022 w121947 (w519411.w791424 d)

theorem w847715 (hinv : w863653.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n < w592994 hinv p I m E) :
    (w558695 hinv p I m E).center n =
      (w519411.w791424
          (w519411.w661455 hinv (w819959 p I m E) n)).comap
        (eqToHom (w254890 hinv p I m E n (Nat.le_of_lt hn))) := by
  have hlen : (w519411.w661455 hinv (w819959 p I m E) n).length = n := by
    have h := w291025 hinv (w819959 p I m E) n
      (fun j hj => w541678 hinv p I m E j (lt_trans hj hn))
    rw [w099519, Nat.zero_add] at h
    exact h
  have w424931 : w519411.w653826
      (w519411.w661455 hinv (w819959 p I m E) n) :=
    w541678 hinv p I m E n hn
  have hsplit : w592994 hinv p I m E
      = (n + 1) + (w592994 hinv p I m E - (n + 1)) := by
    omega
  have h1 : w519411.w661455 hinv (w819959 p I m E)
        (w592994 hinv p I m E)
      = w519411.w661455 hinv (w819959 p I m E)
          ((n + 1) + (w592994 hinv p I m E - (n + 1))) := by
    rw [← hsplit]
  have hseq : w558695 hinv p I m E =
      w519411.w661455 hinv
        (w519411.w227349 hinv
          (w519411.w661455 hinv (w819959 p I m E) n))
        (w592994 hinv p I m E - (n + 1)) := by
    rw [w897950, h1,
      w929819 hinv (w819959 p I m E) (n + 1)
        (w592994 hinv p I m E - (n + 1)),
      w519411.w888594]
  exact w687103 hinv
    (w519411.w661455 hinv (w819959 p I m E) n) n
    hlen w424931 (w592994 hinv p I m E - (n + 1)) (w558695 hinv p I m E) hseq
    (w254890 hinv p I m E n (Nat.le_of_lt hn))

end w555313

namespace w519411

section w167928

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def w495850 (hinv : w863653.{u}) (s : w519411 p I m E) : ℕ :=
  sInf {n : ℕ | w557749 hinv s n}

theorem w596897 (hinv : w863653.{u}) (s : w519411 p I m E) :
    w495850 hinv s = sInf {n : ℕ | w557749 hinv s n} :=
  rfl

def w280855 (hinv : w863653.{u}) (s : w519411 p I m E) :
    w519411 p I m E :=
  w661455 hinv s (w495850 hinv s)

theorem w848417 (hinv : w863653.{u}) (s : w519411 p I m E) :
    w280855 hinv s = w661455 hinv s (w495850 hinv s) :=
  rfl

theorem w585992 (s : w519411 p I m E)
    (h : w791424 s = ⊤) : ¬ w653826 s :=
  fun hs => hs.1 h

theorem w079766 (hinv : w863653.{u})
    (s : w519411 p I m E) (h : ¬ w653826 s) : w495850 hinv s = 0 := by
  have h0 : w557749 hinv s 0 := (w157929 hinv s 0).mpr h
  show sInf {n : ℕ | w557749 hinv s n} = 0
  exact Nat.le_zero.mp (Nat.sInf_le h0)

theorem w588016 (hinv : w863653.{u})
    (s : w519411 p I m E) (h : ¬ w653826 s) : w280855 hinv s = s := by
  have h0 : w495850 hinv s = 0 := w079766 hinv s h
  show w661455 hinv s (w495850 hinv s) = s
  rw [h0, w704925]

theorem w107052 (hinv : w863653.{u})
    (s : w519411 p I m E) (h : w791424 s = ⊤) : w280855 hinv s = s :=
  w588016 hinv s (w585992 s h)

private theorem w274368 (hinv : w863653.{u})
    (s : w519411 p I m E) (j : ℕ) :
    w661455 hinv (w227349 hinv s) j = w661455 hinv s (j + 1) := by
  induction j with
  | zero =>
      show w227349 hinv s = w661455 hinv s (0 + 1)
      rw [w888594, w704925]
  | succ j ih =>
      have h1 : w661455 hinv (w227349 hinv s) (j + 1)
          = w227349 hinv (w661455 hinv (w227349 hinv s) j) :=
        w888594 hinv (w227349 hinv s) j
      have h2 : w661455 hinv s (j + 1 + 1)
          = w227349 hinv (w661455 hinv s (j + 1)) :=
        w888594 hinv s (j + 1)
      rw [h1, h2, ih]

private theorem w166281 (hinv : w863653.{u})
    (s : w519411 p I m E) (j : ℕ) :
    w557749 hinv (w227349 hinv s) j ↔ w557749 hinv s (j + 1) := by
  have e1 : w661455 hinv (w227349 hinv s) (j + 1)
      = w661455 hinv s (j + 1 + 1) :=
    w274368 hinv s (j + 1)
  have e2 : w661455 hinv (w227349 hinv s) j
      = w661455 hinv s (j + 1) := w274368 hinv s j
  show (w661455 hinv (w227349 hinv s) (j + 1)).length
      = (w661455 hinv (w227349 hinv s) j).length ↔
    (w661455 hinv s (j + 1 + 1)).length = (w661455 hinv s (j + 1)).length
  rw [e1, e2]

theorem w940853 (hinv : w863653.{u}) (s : w519411 p I m E)
    (h : w653826 s) (hex : ∃ n : ℕ, w557749 hinv s n) :
    w280855 hinv s = w280855 hinv (w227349 hinv s) := by
  have hmem : w557749 hinv s (w495850 hinv s) := Nat.sInf_mem hex
  have w713276 : w495850 hinv s ≠ 0 := by
    intro h0
    have h1 : ¬ w653826 (w661455 hinv s (w495850 hinv s)) :=
      (w157929 hinv s (w495850 hinv s)).mp hmem
    rw [h0] at h1
    exact h1 h
  have hN : w495850 hinv s = (w495850 hinv s - 1) + 1 := by omega
  have w455385 : w557749 hinv s ((w495850 hinv s - 1) + 1) := by
    rw [← hN]
    exact hmem
  have w508644 : w557749 hinv (w227349 hinv s) (w495850 hinv s - 1) :=
    (w166281 hinv s (w495850 hinv s - 1)).mpr w455385
  have w399561 : w495850 hinv (w227349 hinv s) ≤ w495850 hinv s - 1 :=
    Nat.sInf_le w508644
  have w058347 : ∃ j : ℕ, w557749 hinv (w227349 hinv s) j :=
    ⟨w495850 hinv s - 1, w508644⟩
  have w145499 : w557749 hinv (w227349 hinv s) (w495850 hinv (w227349 hinv s)) :=
    Nat.sInf_mem w058347
  have w216564 : w557749 hinv s (w495850 hinv (w227349 hinv s) + 1) :=
    (w166281 hinv s (w495850 hinv (w227349 hinv s))).mp
      w145499
  have w400025 : w495850 hinv s ≤ w495850 hinv (w227349 hinv s) + 1 :=
    Nat.sInf_le w216564
  have w214820 : w495850 hinv (w227349 hinv s) = w495850 hinv s - 1 := by omega
  show w661455 hinv s (w495850 hinv s)
      = w661455 hinv (w227349 hinv s) (w495850 hinv (w227349 hinv s))
  rw [w214820, w274368 hinv s (w495850 hinv s - 1), ← hN]

theorem w658829 (hinv : w863653.{u}) (s : w519411 p I m E)
    (h : w653826 s) (hex : ∃ n : ℕ, w557749 hinv s n) :
    w280855 hinv s = w280855 hinv (s.v986445 (w868407 s h) hinv) := by
  rw [← w216189 hinv s h]
  exact w940853 hinv s h hex

theorem w887419 (hinv : w863653.{u}) (s : w519411 p I m E) :
    s.v749268 (w280855 hinv s) := by
  rw [w848417]
  have h := w867433 hinv s (Nat.zero_le (w495850 hinv s))
  rwa [w704925] at h

end w167928

end w519411

section w658722

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem w070133 (hinv : w863653.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    w592994 hinv p I m E =
      w519411.w495850 hinv (w819959 p I m E) :=
  rfl

theorem w853674 (hinv : w863653.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    w558695 hinv p I m E =
      w519411.w280855 hinv (w819959 p I m E) :=
  rfl

theorem w426108 (hinv : w863653.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : w519411.w653826 (w819959 p I m E))
    (hex : ∃ n : ℕ, w519411.w557749 hinv (w819959 p I m E) n) :
    w558695 hinv p I m E =
      w519411.w280855 hinv
        ((w819959 p I m E).v986445
          (w519411.w868407 (w819959 p I m E) h) hinv) := by
  rw [w853674]
  exact w519411.w658829 hinv (w819959 p I m E) h hex

theorem w271849 (hinv : w863653.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : ¬ w519411.w653826 (w819959 p I m E)) :
    w558695 hinv p I m E = w819959 p I m E := by
  rw [w853674]
  exact w519411.w588016 hinv (w819959 p I m E) h

theorem w476395 (hinv : w863653.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : w519411.w791424 (w819959 p I m E) = ⊤) :
    w558695 hinv p I m E = w819959 p I m E :=
  w271849 hinv p I m E
    (w519411.w585992 (w819959 p I m E) h)

end w658722

end w947660

end

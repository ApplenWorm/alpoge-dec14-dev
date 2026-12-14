import Mathlib
import R.M29553
import R.M91027
import R.M28420
import R.M37445
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w728936 {X : Scheme.{u}} (h : X = X) (J : X.IdealSheafData) :
    J.comap (eqToHom h) = J := by
  simp

private theorem w615217 {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (J : Z.IdealSheafData) :
    (J.comap (eqToHom h2)).comap (eqToHom h1) = J.comap (eqToHom (h1.trans h2)) := by
  subst h1
  subst h2
  simp

private theorem w107462 {X : Scheme.{u}} (h : X = X) (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, w728936]

private theorem w938885 {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h1)) (List.map (fun D => D.comap (eqToHom h2)) L)
      = List.map (fun D => D.comap (eqToHom (h1.trans h2))) L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih, w615217]

private theorem w353086 {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (h : A = B)
    (hg : g = eqToHom h.symm ≫ f) : f = eqToHom h ≫ g := by
  subst h
  simp only [eqToHom_refl, Category.id_comp] at hg ⊢
  exact hg.symm

private theorem w264168 {X : Scheme.{u}} {d d' : w389887 X} (hd : d = d')
    (i : ℕ) (hobj : d.obj i = d'.obj i) :
    d.center i = (d'.center i).comap (eqToHom hobj) := by
  subst hd
  exact (w728936 hobj _).symm

private theorem w553868 {X : Scheme.{u}} {d d' : w389887 X} (hd : d = d')
    (i : ℕ) (h0 : d.obj i = d'.obj i) (h1 : d.obj (i + 1) = d'.obj (i + 1)) :
    d.map i ≫ eqToHom h0 = eqToHom h1 ≫ d'.map i := by
  subst hd
  simp

private theorem w806553 {A B A' B' A'' B'' : Scheme.{u}}
    (f : A ⟶ B) (M : A'' ⟶ B'') (N : A' ⟶ B')
    (c0 : B'' = B') (c1 : A'' = A') (a : A' = A) (b : B = B')
    (w802658 : B = B'') (hi1 : A = A'')
    (w446696 : M ≫ eqToHom c0 = eqToHom c1 ≫ N)
    (L : N = eqToHom a ≫ f ≫ eqToHom b) :
    f ≫ eqToHom w802658 = eqToHom hi1 ≫ M := by
  subst b
  subst c0
  subst a
  subst c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at w446696 L ⊢
  exact L.symm.trans w446696.symm

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

structure v749268 (s t : w519411 p I m E) : Prop where
  length_le : s.length ≤ t.length
  obj_eq : ∀ i ≤ s.length, s.obj i = t.obj i
  proj_eq : ∀ (i : ℕ) (hi : i ≤ s.length), s.proj i = eqToHom (obj_eq i hi) ≫ t.proj i
  ideal_eq : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.ideal i = (t.ideal i).comap (eqToHom (obj_eq i hi))
  w111417 : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.boundary i = List.map (fun D => D.comap (eqToHom (obj_eq i hi))) (t.boundary i)
  center_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.center i = (t.center i).comap (eqToHom (obj_eq i (Nat.le_of_lt hi)))
  map_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.map i ≫ eqToHom (obj_eq i (Nat.le_of_lt hi)) =
      eqToHom (obj_eq (i + 1) (Nat.succ_le_of_lt hi)) ≫ t.map i

theorem v749268.v419109 (s : w519411 p I m E) : s.v749268 s := by
  refine ⟨le_rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp
  · intro i hi
    exact (w728936 _ _).symm
  · intro i hi
    exact (w107462 _ _).symm
  · intro i hi
    exact (w728936 _ _).symm
  · intro i hi
    simp

theorem v749268.trans {s t r : w519411 p I m E} (h : s.v749268 t)
    (h' : t.v749268 r) : s.v749268 r := by
  have hlen : s.length ≤ t.length := h.length_le
  have hobj : ∀ i ≤ s.length, s.obj i = r.obj i := fun i hi =>
    (h.obj_eq i hi).trans (h'.obj_eq i (hi.trans hlen))
  refine ⟨hlen.trans h'.length_le, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h.proj_eq i hi, h'.proj_eq i (hi.trans hlen), ← Category.assoc, eqToHom_trans]
  · intro i hi
    rw [h.ideal_eq i hi, h'.ideal_eq i (hi.trans hlen), w615217]
  · intro i hi
    rw [h.w111417 i hi, h'.w111417 i (hi.trans hlen), w938885]
  · intro i hi
    rw [h.center_eq i hi, h'.center_eq i (lt_of_lt_of_le hi hlen), w615217]
  · intro i hi
    have hi' : i < t.length := lt_of_lt_of_le hi hlen
    rw [← eqToHom_trans (h.obj_eq i (Nat.le_of_lt hi)) (h'.obj_eq i (Nat.le_of_lt hi')),
      ← eqToHom_trans (h.obj_eq (i + 1) (Nat.succ_le_of_lt hi))
        (h'.obj_eq (i + 1) (Nat.succ_le_of_lt hi')),
      ← Category.assoc, h.map_eq i hi, Category.assoc, h'.map_eq i hi', ← Category.assoc]

theorem w677216 (s : w519411 p I m E)
    (t : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : w863653.{u}) : s.v749268 (s.v986445 t hinv) := by
  have hobj : ∀ i ≤ s.length, s.obj i = (s.v986445 t hinv).obj i := fun i hi =>
    (s.w010241 t hinv hi).symm
  have w700477 : (s.v986445 t hinv).tow389887 = s.w978381 t := s.w186791 t hinv
  refine ⟨?_, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w519411.w811290]
    exact Nat.le_add_right _ _
  · intro i hi
    have key : (s.v986445 t hinv).proj i = eqToHom (hobj i hi).symm ≫ s.proj i := by
      rw [s.w361930 t hinv i]
      exact s.w058621 t hi
    exact w353086 (s.proj i) ((s.v986445 t hinv).proj i) (hobj i hi) key
  · intro i hi
    have key : (s.v986445 t hinv).ideal i = (s.ideal i).comap (eqToHom (hobj i hi).symm) := by
      rw [s.w956625 t hinv i]
      exact s.w473342 t hi
    rw [key, w615217, w728936]
  · intro i hi
    have key : (s.v986445 t hinv).boundary i =
        List.map (fun D => D.comap (eqToHom (hobj i hi).symm)) (s.boundary i) := by
      rw [s.w012705 t hinv i]
      exact s.w383546 t hi
    rw [key, w938885, w107462]
  · intro i hi
    rw [w264168 w700477 i (congrArg (fun d => w389887.obj d i) w700477),
      s.w290759 t hi, w615217, w615217, w728936]
  · intro i hi
    have c0 : (s.v986445 t hinv).obj i = (s.w978381 t).obj i :=
      congrArg (fun d => w389887.obj d i) w700477
    have c1 : (s.v986445 t hinv).obj (i + 1) = (s.w978381 t).obj (i + 1) :=
      congrArg (fun d => w389887.obj d (i + 1)) w700477
    exact w806553 (s.map i) ((s.v986445 t hinv).map i) ((s.w978381 t).map i)
      c0 c1 _ _ _ _ (w553868 w700477 i c0 c1) (s.w010871 t hi)

end w519411

section Invariants

def w679905 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  w610157 (s.boundary s.length) (s.ideal s.length)

def w568880 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) : ℕ :=
  w347878 (w679905 T s)

def w730499 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) : Prop :=
  T.mult ≤ w568880 T s ∧
    (w185976 (w679905 T s) (w568880 T s)).Nonempty

theorem w130027 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    w730499 T s ↔
      T.mult ≤ w568880 T s ∧
        (w185976 (w679905 T s) (w568880 T s)).Nonempty :=
  Iff.rfl

def w735689 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) : ℕ :=
  w479661 (w679905 T s) (w185976 (s.ideal s.length) T.mult)

def w383044 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) : Prop :=
  1 ≤ w735689 T s

theorem w120052 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    w383044 T s ↔ 1 ≤ w735689 T s :=
  Iff.rfl

def w461359 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  w679905 T s ^ T.mult ⊔ s.ideal s.length ^ w735689 T s

theorem w273412 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (w414024 T s J μ).dim = w217395 (s.obj s.length) :=
  rfl

end Invariants

section Call

def w055030 (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (w414024 T s J μ).dim ≤ T.dim) :
    w570236 (s.proj s.length ≫ T.w011900) J μ (s.boundary s.length) :=
  rc (w414024 T s J μ) hd

theorem w773383 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (w414024 T s J μ).dim ≤ T.dim) :
    w562648 hinv T rc s J μ = w084874 hinv s J μ (w055030 T rc s J μ hd) := by
  unfold w562648 w055030
  rw [dif_pos hd]

theorem w121714 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : ¬ (w414024 T s J μ).dim ≤ T.dim) :
    w562648 hinv T rc s J μ = s := by
  unfold w562648
  rw [dif_neg hd]

theorem w063499 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (w414024 T s J μ).dim ≤ T.dim)
    (hm : (w519411.w673309 (w055030 T rc s J μ hd)).tow389887.w817765
      (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult (s.boundary s.length)) :
    w562648 hinv T rc s J μ =
      s.v986445
        ((w519411.w673309 (w055030 T rc s J μ hd)).tow389887.w796055
          (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult (s.boundary s.length) hm)
        hinv := by
  have hr : w130758 s J μ (w055030 T rc s J μ hd) =
      some ((w519411.w673309 (w055030 T rc s J μ hd)).tow389887.w796055
        (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult (s.boundary s.length) hm) := by
    unfold w130758
    exact dif_pos hm
  rw [w773383 hinv T rc s J μ hd]
  unfold w084874
  rw [hr]

end Call

section w459383

variable (hinv : w863653.{u}) (T : w933046.{u})
  (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521)

def w869936 (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    w519411 T.w011900 T.ideal T.mult T.boundary :=
  w562648 hinv T rc s (w679905 T s) (w568880 T s)

def w194352 (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    w519411 T.w011900 T.ideal T.mult T.boundary :=
  w562648 hinv T rc s (w461359 T s) (T.mult * w735689 T s)

theorem w242249 :
    w829392 hinv T rc 0 = w819959 T.w011900 T.ideal T.mult T.boundary :=
  rfl

theorem w550585 (f : ℕ) (h : w730499 T (w829392 hinv T rc f)) :
    w829392 hinv T rc (f + 1) = w869936 hinv T rc (w829392 hinv T rc f) := by
  rw [w829392]
  exact if_pos h

theorem w068784 (f : ℕ) (h : ¬ w730499 T (w829392 hinv T rc f)) :
    w829392 hinv T rc (f + 1) = w829392 hinv T rc f := by
  rw [w829392]
  exact if_neg h

theorem w412355 (f : ℕ) (h : ¬ w730499 T (w829392 hinv T rc f)) :
    ∀ g, f ≤ g → w829392 hinv T rc g = w829392 hinv T rc f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ w730499 T (w829392 hinv T rc n) := by
      rw [ih]
      exact h
    rw [w068784 hinv T rc n hn']
    exact ih

theorem w052973 (F : ℕ)
    (h : ∃ f ≤ F, ¬ w730499 T (w829392 hinv T rc f)) :
    ∀ g, F ≤ g → w829392 hinv T rc g = w829392 hinv T rc F := by
  obtain ⟨f, w369937, hf⟩ := h
  intro g hg
  have key := w412355 hinv T rc f hf
  rw [key g (w369937.trans hg), key F w369937]

theorem w235941 :
    w299262 hinv T rc =
      w829392 hinv T rc (w347878 (w610157 T.boundary T.ideal) + 1) :=
  rfl

theorem w666212 (s₀ : w519411 T.w011900 T.ideal T.mult T.boundary) :
    w988906 hinv T rc s₀ 0 = s₀ :=
  rfl

theorem w529069 (s₀ : w519411 T.w011900 T.ideal T.mult T.boundary)
    (f : ℕ) (h : w383044 T (w988906 hinv T rc s₀ f)) :
    w988906 hinv T rc s₀ (f + 1) =
      w194352 hinv T rc (w988906 hinv T rc s₀ f) := by
  rw [w988906]
  exact if_pos h

theorem w574319
    (s₀ : w519411 T.w011900 T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ w383044 T (w988906 hinv T rc s₀ f)) :
    w988906 hinv T rc s₀ (f + 1) = w988906 hinv T rc s₀ f := by
  rw [w988906]
  exact if_neg h

theorem w228262
    (s₀ : w519411 T.w011900 T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ w383044 T (w988906 hinv T rc s₀ f)) :
    ∀ g, f ≤ g → w988906 hinv T rc s₀ g = w988906 hinv T rc s₀ f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ w383044 T (w988906 hinv T rc s₀ n) := by
      rw [ih]
      exact h
    rw [w574319 hinv T rc s₀ n hn']
    exact ih

theorem w302224
    (s₀ : w519411 T.w011900 T.ideal T.mult T.boundary) (F : ℕ)
    (h : ∃ f ≤ F, ¬ w383044 T (w988906 hinv T rc s₀ f)) :
    ∀ g, F ≤ g → w988906 hinv T rc s₀ g = w988906 hinv T rc s₀ F := by
  obtain ⟨f, w369937, hf⟩ := h
  intro g hg
  have key := w228262 hinv T rc s₀ f hf
  rw [key g (w369937.trans hg), key F w369937]

theorem w955137 :
    w778981 hinv T rc =
      w988906 hinv T rc (w299262 hinv T rc)
        (w735689 T (w299262 hinv T rc) + 1) :=
  rfl

theorem w604041 :
    w458997 hinv T rc =
      (w778981 hinv T rc).v986445
        (w519411.w673309
          (w596037 hinv
            (w414024 T (w778981 hinv T rc)
              ((w778981 hinv T rc).ideal (w778981 hinv T rc).length) T.mult)))
        hinv :=
  rfl

theorem w365948 (h : (w185976 T.ideal T.mult).Nonempty) :
    w541438 hinv T rc = (w458997 hinv T rc).w134221 := by
  unfold w541438
  rw [if_neg h.ne_empty]

end w459383

end w947660

end

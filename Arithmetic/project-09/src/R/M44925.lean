import Mathlib
import R.M78985
import R.M40628
import R.M10459
import R.M23363
import R.M91027
import R.M68916
import R.M99844
import R.M16430
import R.M04346
import R.M93968
import R.M20838
import R.M81686
import R.M85715
import R.M11996
import R.M92362
import R.M49351
import R.M29989
import R.M96559
import R.M58775
import R.M47130
import R.M62695
import R.M17476
import R.M88987
import R.M07460
import R.M49967
import R.M19847
import R.M99152
import R.M16639
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w535969

section Lists

variable {Y : Scheme.{u}}

theorem w977349 (L : List Y.IdealSheafData) : w933046.w189128 L L :=
  w933046.w189128.v419109 L

theorem w853425 {L L' : List Y.IdealSheafData}
    (h : w933046.w189128 L L') : w933046.w189128 L' L :=
  h.symm

theorem w684242 (L : List Y.IdealSheafData) :
    w933046.w189128 (w933046.w063304 L) L := by
  rw [w933046.w384787]
  induction L with
  | nil => simp [w933046.w063304]
  | cons D L w602276 =>
    by_cases h : D = ⊤
    · simp [w933046.w063304, h]
    · simp [w933046.w063304, h]

theorem w998750 {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h₁ : w933046.w189128 L₁ L₁')
    (h₂ : w933046.w189128 L₂ L₂') :
    w933046.w189128 (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.v508423 h₂

theorem w651389 {D : Y.IdealSheafData} {L L' : List Y.IdealSheafData}
    (h : w933046.w189128 L L') :
    w933046.w189128 (D :: L) (D :: L') :=
  w998750 (w977349 [D]) h

theorem w317220 {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h : w933046.w189128 (L₁ ++ L₂) (L₁' ++ L₂'))
    (h₁ : w933046.w189128 L₁ L₁') :
    w933046.w189128 L₂ L₂' := by
  rw [w933046.w384787] at h h₁ ⊢
  rw [w933046.w790297, w933046.w790297, h₁] at h
  exact List.append_cancel_left h

theorem w901933 :
    w933046.w189128 [(⊤ : Y.IdealSheafData)] ([] : List Y.IdealSheafData) := by
  rw [w933046.w384787]
  simp [w933046.w063304]

private theorem w805479 {Z : Scheme.{u}} :
    w933046.w063304 [(⊤ : Z.IdealSheafData)] = [] := by
  simp [w933046.w063304]

theorem w171848 {L L' : List Y.IdealSheafData}
    (h : w933046.w189128 L L') :
    w933046.w189128 (L ++ [(⊤ : Y.IdealSheafData)]) L' := by
  rw [w933046.w384787] at h ⊢
  rw [w933046.w790297, h, w805479, List.append_nil]

end Lists

@[reducible] noncomputable def w016908 (S : w933046.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) : w933046.{u} :=
  @w933046.mk S.base S.instField X' (q ≫ S.w011900) (S.ideal.comap q) S.mult
    (w933046.w063304 (S.boundary.map fun D => D.comap q))

section Splitting

theorem w809946 (R : w933046.{u})
    (t : w519411 R.w011900 R.ideal R.mult R.boundary) :
    t.boundary t.length =
      R.boundary.map (t.v412612 t.length) ++
        t.w512112 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [← w519411.w292729 t t.length le_rfl, ← w389887.w455864,
    List.append_nil]

theorem w148164 (R : w933046.{u})
    (t : w519411 R.w011900 R.ideal R.mult R.boundary) :
    R.boundary.length ≤ (t.boundary t.length).length := by
  have h : t.w512112 R.boundary t.length = t.boundary t.length :=
    w519411.w292729 t t.length le_rfl
  have h3 : (t.boundary t.length).length = R.boundary.length + t.length := by
    rw [← h]
    exact w389887.w190400 _ _ _
  omega

theorem w242155 (R : w933046.{u})
    (t : w519411 R.w011900 R.ideal R.mult R.boundary)
    (i : ℕ) (hi : i < R.boundary.length) :
    (t.boundary t.length)[i]'(lt_of_lt_of_le hi (w148164 R t)) =
      t.v412612 t.length (R.boundary[i]'hi) := by
  have w428092 : i < (R.boundary.map (t.v412612 t.length)).length := by
    simpa using hi
  have h := w809946 R t
  rw [List.getElem_of_eq h, List.getElem_append_left w428092, List.getElem_map]

theorem w207806 (R : w933046.{u})
    (t : w519411 R.w011900 R.ideal R.mult R.boundary) :
    (t.boundary t.length).drop R.boundary.length =
      t.w512112 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [w809946 R t]
  exact List.drop_left' (by simp)

theorem w308850 (R : w933046.{u})
    (t : w519411 R.w011900 R.ideal R.mult R.boundary) :
    (t.boundary t.length).take R.boundary.length =
      R.boundary.map (t.v412612 t.length) := by
  rw [w809946 R t]
  simp

end Splitting

section Count

noncomputable def w515628 (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (n : ℕ) : ℕ :=
  (w933046.w063304 ((S.boundary.take n).map fun D => D.comap q)).length

@[simp] theorem w963900 (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    w515628 S q 0 = 0 := by
  simp [w515628, w933046.w063304]

theorem w507619 (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (w986228 : (S.boundary[i]'hi).comap q = ⊤) :
    w515628 S q (i + 1) = w515628 S q i := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have w967991 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold w515628
  rw [w967991]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [w933046.w790297, w986228, w805479, List.append_nil]

private theorem w993627 {Z : Scheme.{u}} (D : Z.IdealSheafData)
    (h : D ≠ ⊤) : w933046.w063304 [D] = [D] := by
  simp [w933046.w063304, h]

theorem w229687 (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (w372514 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    w515628 S q (i + 1) = w515628 S q i + 1 := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have w967991 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold w515628
  rw [w967991]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [w933046.w790297, w993627 _ w372514,
    List.length_append]
  simp

theorem w706058 (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    w515628 S q S.boundary.length = (w016908 S q).boundary.length := by
  have h : S.boundary.take S.boundary.length = S.boundary := by simp
  show (w933046.w063304 ((S.boundary.take S.boundary.length).map
      fun D => D.comap q)).length = (w016908 S q).boundary.length
  rw [h]

theorem w068033 (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (w372514 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    w515628 S q i < (w016908 S q).boundary.length := by
  have hsucc := w229687 S q i hi w372514
  have w428092 : (S.boundary.map fun D => D.comap q) =
      ((S.boundary.take (i + 1)).map fun D => D.comap q) ++
        ((S.boundary.drop (i + 1)).map fun D => D.comap q) := by
    rw [← List.map_append, List.take_append_drop]
  have hlen : (w016908 S q).boundary.length =
      (w933046.w063304 ((S.boundary.take (i + 1)).map fun D => D.comap q)).length +
        (w933046.w063304
          ((S.boundary.drop (i + 1)).map fun D => D.comap q)).length := by
    show (w933046.w063304 (S.boundary.map fun D => D.comap q)).length = _
    rw [w428092, w933046.w790297, List.length_append]
  have w799057 : w515628 S q (i + 1) =
      (w933046.w063304 ((S.boundary.take (i + 1)).map fun D => D.comap q)).length := rfl
  omega

private theorem w612838.{v} {α : Type v} (l l' : List α) (n n' : ℕ)
    (hl : l = l') (hn : n = n') (h : n < l.length) (h' : n' < l'.length) :
    l[n]'h = l'[n']'h' := by
  subst hl
  subst hn
  rfl

private theorem w087087.{v} {α : Type v} :
    ∀ (A : List α) (x : α) (B : List α) (h : A.length < (A ++ x :: B).length),
      (A ++ x :: B)[A.length]'h = x := by
  intro A
  induction A with
  | nil => intro x B h; rfl
  | cons a t ih =>
      intro x B h
      have hb : t.length < (t ++ x :: B).length := by
        rw [List.length_append, List.length_cons]
        omega
      exact ih x B hb

private theorem w724891 {Z : Scheme.{u}} (D : Z.IdealSheafData) (hD : D ≠ ⊤)
    (L : List Z.IdealSheafData) :
    w933046.w063304 (D :: L) = D :: w933046.w063304 L := by
  have h : w933046.w063304 ([D] ++ L)
      = w933046.w063304 [D] ++ w933046.w063304 L := by
    rw [w933046.w790297]
  rw [w993627 D hD] at h
  simpa using h

theorem w752524 (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (w372514 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    (w016908 S q).boundary[w515628 S q i]'(w068033 S q i hi w372514) =
      (S.boundary[i]'hi).comap q := by
  have w551031 : S.boundary.drop i = (S.boundary[i]'hi) :: S.boundary.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hsplit : S.boundary
      = S.boundary.take i ++ ((S.boundary[i]'hi) :: S.boundary.drop (i + 1)) := by
    rw [← w551031, List.take_append_drop]
  have w909957 : S.boundary.map (fun D => D.comap q)
      = (S.boundary.take i).map (fun D => D.comap q)
        ++ ((S.boundary[i]'hi).comap q :: (S.boundary.drop (i + 1)).map (fun D => D.comap q)) := by
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons]
  have w697943 : w933046.w063304 (S.boundary.map (fun D => D.comap q))
      = w933046.w063304 ((S.boundary.take i).map (fun D => D.comap q))
        ++ ((S.boundary[i]'hi).comap q ::
            w933046.w063304 ((S.boundary.drop (i + 1)).map (fun D => D.comap q))) := by
    rw [w909957, w933046.w790297, w724891 _ w372514]
  have hlt : (w933046.w063304 ((S.boundary.take i).map (fun D => D.comap q))).length
      < (w933046.w063304 (S.boundary.map (fun D => D.comap q))).length := by
    rw [w697943, List.length_append, List.length_cons]
    omega
  have hbound :
      (w933046.w063304 ((S.boundary.take i).map (fun D => D.comap q))).length
      < (w933046.w063304 ((S.boundary.take i).map (fun D => D.comap q))
          ++ ((S.boundary[i]'hi).comap q ::
            w933046.w063304
              ((S.boundary.drop (i + 1)).map (fun D => D.comap q)))).length := by
    rw [List.length_append, List.length_cons]
    omega
  have w802162 : (w016908 S q).boundary
      = w933046.w063304 (S.boundary.map (fun D => D.comap q)) := rfl
  have w890153 : w515628 S q i
      = (w933046.w063304 ((S.boundary.take i).map (fun D => D.comap q))).length := rfl
  have main :
      (w933046.w063304 (S.boundary.map (fun D => D.comap q)))[
        (w933046.w063304 ((S.boundary.take i).map (fun D => D.comap q))).length]'hlt
        = (S.boundary[i]'hi).comap q :=
    (w612838 _ _ _ _ w697943 rfl hlt hbound).trans
      (w087087 _ _ _ hbound)
  exact (w612838 _ _ _ _ w802162 w890153 (w068033 S q i hi w372514) hlt).trans main

end Count

section Comparison

variable (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
  (s : w519411 S.w011900 S.ideal S.mult S.boundary)
  (s' : w519411 (w016908 S q).w011900 (w016908 S q).ideal
      (w016908 S q).mult (w016908 S q).boundary)
  (D : w648944 q s'.w134221.tow129261 s.w134221.tow129261)

theorem w051505 :
    D.v387898 ≫ s.proj s.length = s'.proj s'.length ≫ q := by
  have h := D.w387715.w
  have e1 : s.w134221.tow129261.w011900 s.w134221.tow129261.length
      = s.proj s.length := w850997 s _
  have e2 : s'.w134221.tow129261.w011900 s'.w134221.tow129261.length
      = s'.proj s'.length := w850997 s' _
  rw [e1, e2] at h
  exact h

theorem w344219 :
    D.v387898 ≫ (s.proj s.length ≫ S.w011900) =
      s'.proj s'.length ≫ (q ≫ S.w011900) := by
  have h := w051505 S q s s' D
  have h2 : (D.v387898 ≫ s.proj s.length) ≫ S.w011900
      = (s'.proj s'.length ≫ q) ≫ S.w011900 :=
    congrArg (fun f => CategoryStruct.comp f S.w011900) h
  exact (Category.assoc D.v387898 (s.proj s.length) S.w011900).symm.trans
    (h2.trans (Category.assoc (s'.proj s'.length) q S.w011900))

theorem w071282 [AlgebraicGeometry.Smooth q] (w361756 : w309387.{u})
    (hV : S.v225906) (hV' : (w016908 S q).v225906) :
    s'.ideal s'.length = (s.ideal s.length).comap D.v387898 ∧
      w933046.w189128 (s'.boundary s'.length)
        ((s.boundary s.length).map fun A => A.comap D.v387898) := by
  have w770258 : AlgebraicGeometry.Flat q := inferInstance
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact w570236.w052950 w653086 hV s.w134221 i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact w570236.w052950 w653086 hV' s'.w134221 j hj
  exact w648944.w536708 s s' D rfl
    (w684242 (S.boundary.map fun A => A.comap q)) hN hN'

private theorem w660942 {A B C : Scheme.{u}} (e : A ⟶ B) (f : A ⟶ C)
    (g : B ⟶ C) (h : e ≫ g = f) (M : C.IdealSheafData) :
    M.comap f = (M.comap g).comap e := by
  subst h
  simp [Scheme.IdealSheafData.comap_comp]

theorem w194532 [AlgebraicGeometry.Flat q] (w361756 : w309387.{u})
    (hV : S.v225906) (hV' : (w016908 S q).v225906) (M : S.scheme.IdealSheafData) :
    (s.v412612 s.length M).comap D.v387898 = s'.v412612 s'.length (M.comap q) := by
  have w994132 : s.w134221.tow129261.w011900 0 = s.isoZero.hom := by
    rw [w850997 s 0, w519411.w046400,
      w389887.v161519]
  have w205444 : s'.w134221.tow129261.w011900 0 = s'.isoZero.hom := by
    rw [w850997 s' 0, w519411.w046400,
      w389887.v161519]
  have hsq := w648944.w542907 D 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rw [w994132, w205444] at hsq
  have hs : s.v412612 0 M = M.comap s.isoZero.hom := w389887.w173812 _ M
  have hs' : s'.v412612 0 (M.comap q) = (M.comap q).comap s'.isoZero.hom :=
    w389887.w173812 _ (M.comap q)
  have h1 : (M.comap q).comap s'.isoZero.hom = M.comap (s'.isoZero.hom ≫ q) :=
    (w660942 s'.isoZero.hom (s'.isoZero.hom ≫ q) q rfl M).symm
  have h2 : M.comap (s'.isoZero.hom ≫ q)
      = (M.comap s.isoZero.hom).comap (D.w713498 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    w660942 (D.w713498 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      (s'.isoZero.hom ≫ q) s.isoZero.hom hsq M
  have h3 : (M.comap s.isoZero.hom).comap (D.w713498 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      = (s.v412612 0 M).comap (D.w713498 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    congrArg (fun I : (s.obj 0).IdealSheafData =>
      I.comap (D.w713498 0 (Nat.zero_le _) 0 (Nat.zero_le _))) hs.symm
  have w579418 : s'.v412612 0 (M.comap q)
      = (s.v412612 0 M).comap (D.w713498 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    hs'.trans (h1.trans (h2.trans h3))
  refine (w648944.w563935 D (fun i => s.v412612 i M)
    (fun j => s'.v412612 j (M.comap q)) ?_ ?_ w579418 ?_ ?_).symm
  · intro i hi
    exact w570236.w052950 w653086 hV s.w134221 i hi
  · intro j hj
    exact w570236.w052950 w653086 hV' s'.w134221 j hj
  · intro i _
    exact w389887.w487520 _ i M
  · intro j _
    exact w389887.w487520 _ j (M.comap q)

theorem w823921 [AlgebraicGeometry.Flat q] (w254445 : w309387.{u})
    (hV : S.v225906) (hV' : (w016908 S q).v225906)
    (i : ℕ) (hi : i < S.boundary.length) (w986228 : (S.boundary[i]'hi).comap q = ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (w148164 S s))).comap D.v387898 =
      ⊤ := by
  have h1 : (s.boundary s.length)[i]'(lt_of_lt_of_le hi (w148164 S s))
      = s.v412612 s.length (S.boundary[i]'hi) := w242155 S s i hi
  have h2 := w194532 S q s s' D w254445 hV hV' (S.boundary[i]'hi)
  rw [h1, h2, w986228, w389887.w141107]
  rfl

theorem w911116 [AlgebraicGeometry.Flat q] (w254445 : w309387.{u})
    (hV : S.v225906) (hV' : (w016908 S q).v225906)
    (i : ℕ) (hi : i < S.boundary.length) (w372514 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (w148164 S s))).comap D.v387898 =
      (s'.boundary s'.length)[w515628 S q i]'(lt_of_lt_of_le
        (w068033 S q i hi w372514) (w148164 (w016908 S q) s')) := by
  have h1 := w242155 S s i hi
  have h2 := w242155 (w016908 S q) s' (w515628 S q i)
    (w068033 S q i hi w372514)
  have h3 := w752524 S q i hi w372514
  rw [h1, h2, h3]
  exact w194532 S q s s' D w254445 hV hV' (S.boundary[i]'hi)

private theorem w241355 {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (hf : f (L[n]'hn) = ⊤) (M : List Z.IdealSheafData)
    (h : w933046.w189128 ((L.take n).map f) M) :
    w933046.w189128 ((L.take (n + 1)).map f) M := by
  rw [List.take_succ_eq_append_getElem hn, List.map_append, List.map_cons, List.map_nil, hf]
  exact w171848 h

private theorem w546027 {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (M : List Z.IdealSheafData) (m : ℕ) (hm : m < M.length)
    (hf : f (L[n]'hn) = M[m]'hm)
    (h : w933046.w189128 ((L.take n).map f) (M.take m)) :
    w933046.w189128 ((L.take (n + 1)).map f) (M.take (m + 1)) := by
  rw [List.take_succ_eq_append_getElem hn, List.take_succ_eq_append_getElem hm, List.map_append,
    List.map_cons, List.map_nil, hf]
  exact w998750 h (w977349 _)

theorem w871375 [AlgebraicGeometry.Flat q] (w254445 : w309387.{u})
    (hV : S.v225906) (hV' : (w016908 S q).v225906) :
    ∀ n : ℕ, n ≤ S.boundary.length →
      w933046.w189128
        (((s.boundary s.length).take n).map fun A => A.comap D.v387898)
        ((s'.boundary s'.length).take (w515628 S q n)) := by
  intro n
  induction n with
  | zero =>
      intro _
      rw [w963900]
      simp only [List.take_zero, List.map_nil]
      exact w977349 _
  | succ n ih =>
      intro hn
      have hi : n < S.boundary.length := by omega
      have ihn := ih (le_of_lt hi)
      have hnlt : n < (s.boundary s.length).length :=
        lt_of_lt_of_le hi (w148164 S s)
      by_cases w986228 : (S.boundary[n]'hi).comap q = ⊤
      · have w890153 : w515628 S q (n + 1) = w515628 S q n :=
          w507619 S q n hi w986228
        have htop : ((s.boundary s.length)[n]'hnlt).comap D.v387898 = ⊤ :=
          w823921 S q s s' D w254445 hV hV' n hi w986228
        rw [w890153]
        exact w241355 (fun A => A.comap D.v387898)
          (s.boundary s.length) n hnlt htop _ ihn
      · have w890153 : w515628 S q (n + 1) = w515628 S q n + 1 :=
          w229687 S q n hi w986228
        have w151901 : w515628 S q n < (s'.boundary s'.length).length :=
          lt_of_lt_of_le (w068033 S q n hi w986228)
            (w148164 (w016908 S q) s')
        have hgp : ((s.boundary s.length)[n]'hnlt).comap D.v387898
            = (s'.boundary s'.length)[w515628 S q n]'w151901 :=
          w911116 S q s s' D w254445 hV hV' n hi w986228
        rw [w890153]
        exact w546027 (fun A => A.comap D.v387898)
          (s.boundary s.length) n hnlt (s'.boundary s'.length) (w515628 S q n) w151901 hgp ihn

private theorem w297573 {Z : Scheme.{u}}
    {L L' M M' : List Z.IdealSheafData}
    (h : w933046.w189128 L M) (hL : L' = L) (hM : M' = M) :
    w933046.w189128 L' M' := by
  subst hL
  subst hM
  exact h

theorem w072333 [AlgebraicGeometry.Flat q] (w254445 : w309387.{u})
    (hV : S.v225906) (hV' : (w016908 S q).v225906) :
    w933046.w189128
      ((s'.boundary s'.length).drop (w016908 S q).boundary.length)
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.v387898) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact w570236.w052950 w653086 hV s.w134221 i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact w570236.w052950 w653086 hV' s'.w134221 j hj
  have w491845 : w933046.w189128 (s'.boundary s'.length)
      ((s.boundary s.length).map fun A => A.comap D.v387898) :=
    (w648944.w536708 s s' D rfl
      (w684242 (S.boundary.map fun A => A.comap q)) hN hN').2
  have w967991 := w871375 S q s s' D w254445 hV hV' S.boundary.length le_rfl
  rw [w706058] at w967991
  have w348997 : (s'.boundary s'.length).take (w016908 S q).boundary.length ++
      (s'.boundary s'.length).drop (w016908 S q).boundary.length = s'.boundary s'.length :=
    List.take_append_drop _ _
  have hsplit : (((s.boundary s.length).take S.boundary.length).map fun A => A.comap D.v387898) ++
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.v387898) =
      (s.boundary s.length).map fun A => A.comap D.v387898 := by
    rw [← List.map_append, List.take_append_drop]
  refine w317220 ?_ w967991.symm
  exact w297573 w491845 w348997 hsplit

private theorem w035667 (k : Type u) [Field k] [IsNoetherianRing k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (w217862 : AlgebraicGeometry.Smooth p) (hfp : AlgebraicGeometry.LocallyOfFiniteType p)
    (w800729 : AlgebraicGeometry.Smooth h)
    (hfc : AlgebraicGeometry.LocallyOfFiniteType (h ≫ p))
    (I : X.IdealSheafData) (m : ℕ) :
    w947660.w460834 k (h ≫ p) (I.comap h) m = (w947660.w460834 k p I m).comap h := by
  have := w217862
  have := hfp
  have := w800729
  have := hfc
  exact w947660.w823034 k p h I m

private theorem w161865 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p p' : X ⟶ Spec (CommRingCat.of k))
    (hf : AlgebraicGeometry.LocallyOfFiniteType p)
    (hf' : AlgebraicGeometry.LocallyOfFiniteType p')
    (hp : p = p') (I I' : X.IdealSheafData) (hI : I = I') (m : ℕ) :
    w947660.w460834 k p I m = w947660.w460834 k p' I' m := by
  subst hI
  subst hp
  rfl

theorem w225987 [AlgebraicGeometry.Smooth q] (w254445 : w309387.{u})
    (hV : S.v225906) (hV' : (w016908 S q).v225906)
    (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w324397 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (w016908 S q).w011900))
    (w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900)) :
    (w134973.w674287 S s w657588).comap D.v387898 = w134973.w674287 (w016908 S q) s' w324397 := by
  have w106513 : AlgebraicGeometry.Smooth D.v387898 := w648944.w005428 D
  have hcomp : D.v387898 ≫ (s.proj s.length ≫ S.w011900)
      = s'.proj s'.length ≫ (q ≫ S.w011900) := w344219 S q s s' D
  have w508180 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (q ≫ S.w011900)) := w324397
  have w924982 : AlgebraicGeometry.LocallyOfFiniteType
      (D.v387898 ≫ (s.proj s.length ≫ S.w011900)) := by
    rw [hcomp]
    exact w508180
  have w759487 : s'.ideal s'.length = (s.ideal s.length).comap D.v387898 :=
    (w071282 S q s s' D w254445 hV hV').1
  have e1 := w134973.w736841 S s w657588
  have e2 := w134973.w736841 (w016908 S q) s' w324397
  have h1 : (w134973.w674287 S s w657588).comap D.v387898
      = (w947660.w460834 S.base (s.proj s.length ≫ S.w011900) (s.ideal s.length)
          S.mult).comap D.v387898 :=
    congrArg (fun J : (s.obj s.length).IdealSheafData => J.comap D.v387898) e1
  have h2 := w035667 S.base (s.proj s.length ≫ S.w011900) D.v387898
    w387345 w657588 w106513 w924982 (s.ideal s.length) S.mult
  have h3 := w161865 S.base (D.v387898 ≫ (s.proj s.length ≫ S.w011900))
    (s'.proj s'.length ≫ (q ≫ S.w011900)) w924982 w508180 hcomp
    ((s.ideal s.length).comap D.v387898) (s'.ideal s'.length) w759487.symm S.mult
  have h4 : w947660.w460834 S.base (s'.proj s'.length ≫ (q ≫ S.w011900))
      (s'.ideal s'.length) S.mult = w134973.w674287 (w016908 S q) s' w324397 := e2.symm
  exact h1.trans (h2.symm.trans (h3.trans h4))

private theorem w114516 {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    w933046.mk k X p I m E = w933046.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

theorem w846176 [AlgebraicGeometry.Smooth q] (w254445 : w309387.{u})
    (hV : S.v225906) (hV' : (w016908 S q).v225906)
    (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w324397 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (w016908 S q).w011900))
    (w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep w987625 : ℕ) :
    ((w461099.w187242 S s w657588 extra keep).w140027 (s'.obj s'.length)
          (D.v387898 ≫ (w461099.w187242 S s w657588 extra keep).w011900)
          D.v387898).w430183
        (@List.append (s'.obj s'.length).IdealSheafData
          (extra.map fun A => A.comap D.v387898)
          ((s'.boundary s'.length).drop w987625)) =
      w461099.w187242 (w016908 S q) s' w324397
        (extra.map fun A => A.comap D.v387898) w987625 := by
  refine w114516 (k := S.base) (inst := S.instField) (X := s'.obj s'.length)
    (p := D.v387898 ≫ (w461099.w187242 S s w657588 extra keep).w011900)
    (p' := (w461099.w187242 (w016908 S q) s' w324397
      (extra.map fun A => A.comap D.v387898) w987625).w011900)
    (I := (w461099.w187242 S s w657588 extra keep).ideal.comap D.v387898)
    (I' := (w461099.w187242 (w016908 S q) s' w324397
      (extra.map fun A => A.comap D.v387898) w987625).ideal)
    (m := (w461099.w187242 S s w657588 extra keep).mult)
    (m' := (w461099.w187242 (w016908 S q) s' w324397
      (extra.map fun A => A.comap D.v387898) w987625).mult)
    (E := @List.append (s'.obj s'.length).IdealSheafData
      (extra.map fun A => A.comap D.v387898) ((s'.boundary s'.length).drop w987625))
    (E' := (w461099.w187242 (w016908 S q) s' w324397
      (extra.map fun A => A.comap D.v387898) w987625).boundary)
    (hp := ?_) (hI := ?_) (hm := ?_) (hE := ?_)
  · simp only [w134973.w046604]
    exact w344219 S q s s' D
  · simp only [w134973.w722761]
    exact w225987 S q s s' D w254445 hV hV' w657588 w324397 w387345
  · rfl
  · rfl

end Comparison

end w535969

end w947660

end

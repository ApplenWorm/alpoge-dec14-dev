module
public import P.M42796
public import P.M59638
public import P.M17602

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w334622
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) (p : v921748 L)

namespace w129045

def w316726 (ξ : ℝ≥0) (x : w142571 v642603) : w142571 v642603 := if ξ = 0 then w142571.v665726 else x.v563462 (ξ : ℝ)

variable {K : Type} [Field K] (M : w058570 K)

theorem w287534 (ξ : ℝ≥0) {x : w142571 v642603} (hx : x.v818032) : M.F (w316726 ξ x) = ξ • M.F x := by
  unfold w316726
  split_ifs with hξ
  · subst hξ
    rw [M.w646749, w903466.v720974]
  · exact M.scale ξ x hξ hx

theorem w517027 (ξ : ℝ≥0) {x : w142571 v642603} {J : Finset v642603} (hx : x.v818032) (w513829 : x.w892331 J) :
    (w316726 ξ x).v818032 ∧ (w316726 ξ x).w892331 J := by
  unfold w316726
  split_ifs with hξ
  · exact ⟨w982588.zero, w142571.w413883⟩
  · have h0 : (0 : ℝ) < (ξ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hξ)
    exact ⟨w982588.scale hx h0, w513829.v563462 h0⟩

theorem w215059 {ι : Type} (g : w354531 v642603) (l : List ι) (v : ι → M.M.F) :
    (l.map fun i => g • v i).foldr (· ⊞₂ ·) 0 = g • (l.map v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.foldr_nil, w058570.v050755, M.w396783]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    simp only [w058570.v050755]
    rw [M.w648701]

theorem w485253 {ι : Type} [DecidableEq ι] (I : ι → Finset v642603) (l : List ι) (x : ι → w142571 v642603) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).v818032 ∧ (x i).w892331 (I i)) :
    (w142571.w849374 (l.map x)).v818032 ∧ (w142571.w849374 (l.map x)).w892331 (l.toFinset.biUnion I) ∧
      (l.map fun i => M.F (x i)).foldr (· ⊞₂ ·) 0 = M.F (w142571.w849374 (l.map x)) := by
  induction l with
  | nil => exact ⟨w982588.zero, w142571.w413883, M.w646749.symm⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij)
      (fun i hi => hx i (List.mem_cons_of_mem a hi))
    have hxa := hx a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => hnd.1 (he ▸ hj'))
    have e : w142571.w849374 ((a :: l).map x) = (x a).add (w142571.w849374 (l.map x)) := rfl
    rw [e, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨w982588.add hxa.1 ih'.1 hxa.2 ih'.2.1 hd, hxa.2.add ih'.2.1 hd, ?_⟩
    simp only [List.map_cons, List.foldr_cons]
    rw [ih'.2.2, M.add _ _ _ _ hxa.2 ih'.2.1 hd]

theorem w869368 {ι : Type} [DecidableEq ι] (I : ι → Finset v642603) (l : List ι) (x y : ι → w142571 v642603) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).v818032 ∧ (x i).w892331 (I i))
    (hy : ∀ i ∈ l, (y i).v818032 ∧ (y i).w892331 (I i)) (hxy : ∀ i ∈ l, M.F (x i) ⊞₂ M.F (y i) = 0) :
    M.F (w142571.w849374 (l.map x)) ⊞₂ M.F (w142571.w849374 (l.map y)) = 0 := by
  induction l with
  | nil => rw [show w142571.w849374 (([] : List ι).map x) = w142571.v665726 from rfl,
      show w142571.w849374 (([] : List ι).map y) = w142571.v665726 from rfl, M.w646749, w360789]
  | cons a l ih =>
    have w005494 := List.nodup_cons.mp hnd
    have w741681 : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j) :=
      fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij
    have hx' : ∀ i ∈ l, (x i).v818032 ∧ (x i).w892331 (I i) := fun i hi => hx i (List.mem_cons_of_mem a hi)
    have hy' : ∀ i ∈ l, (y i).v818032 ∧ (y i).w892331 (I i) := fun i hi => hy i (List.mem_cons_of_mem a hi)
    have ih' := ih w005494.2 w741681 hx' hy' (fun i hi => hxy i (List.mem_cons_of_mem a hi))
    have w986635 := w485253 M I l x w005494.2 w741681 hx'
    have w419095 := w485253 M I l y w005494.2 w741681 hy'
    have hxa := hx a List.mem_cons_self
    have hya := hy a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => w005494.1 (he ▸ hj'))
    rw [show w142571.w849374 ((a :: l).map x) = (x a).add (w142571.w849374 (l.map x)) from rfl,
      show w142571.w849374 ((a :: l).map y) = (y a).add (w142571.w849374 (l.map y)) from rfl,
      M.add _ _ _ _ hxa.2 w986635.2.1 hd, M.add _ _ _ _ hya.2 w419095.2.1 hd, w661912 (M.F (x a)), w661912 (M.F (y a))]
    have p1 : w903466.w478944 (M.F (x a)) (M.F (y a)) (M.F (w142571.w849374 (l.map x))) := by
      unfold w903466.w478944
      rw [M.w914592 w986635.2.1 hxa.2 hd.symm, M.w914592 w986635.2.1 hya.2 hd.symm, add_zero]
    have p2 : w903466.w478944 (M.F (x a)) (M.F (y a)) (M.F (w142571.w849374 (l.map y))) := by
      unfold w903466.w478944
      rw [M.w914592 w419095.2.1 hxa.2 hd.symm, M.w914592 w419095.2.1 hya.2 hd.symm, add_zero]
    exact (w710409 (hxy a List.mem_cons_self) ih' p1 p2).1

theorem v443867 (c : ℝ≥0) (g : w328301) (J : Finset v642603) :
    c • (w036615.mk g J).top M = g • M.F (w316726 c (w142571.F (w253013 J))) := by
  have hp : (w142571.F (w253013 J)).v818032 := by
    have := w437213 (w063112.w977788 J)
    rwa [w787874] at this
  rw [w036615.v385934, w287534 M c hp]
  show c • (g • M.F (w142571.F (Setoid.ker (w886509 J)))) = _
  rw [w787874]
  exact (w027568 M g c _).symm

theorem v557855 (c : ℝ≥0) (g : w328301) (J : Finset v642603) :
    c • (w036615.mk g J).v480196 M = g • M.F (w316726 c (w142571.w747705 ⊤ J)) := by
  rw [w287534 M c (w497121 J)]
  exact (w027568 M g c _).symm

theorem w945564 (c : ℝ≥0) (J : Finset v642603) :
    M.F (w316726 c (w142571.F (w253013 J))) ⊞₂ M.F (w316726 c (w142571.w747705 ⊤ J)) = 0 := by
  rw [w287534 M c (w437213 (w063112.w977788 J) |> fun h => by rwa [w787874] at h), w287534 M c (w497121 J)]
  exact w560912.w880964.smul (M.w562655 J) c

end w129045

theorem w100164 {ι : Type} (s : Finset ι) (g : w328301) (I : ι → Finset v642603)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    w560912.w880964 (h.w420401 p (w381257 s fun i => c i • (w036615.mk g (I i)).top h.W))
      (h.w420401 p (w381257 s fun i => c i • (w036615.mk g (I i)).v480196 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have w675870 : ∀ J : Finset v642603, (w142571.F (w253013 J)).v818032 := fun J => by
    have := w437213 (w063112.w977788 J)
    rwa [w787874] at this
  have hT : ∀ i ∈ s.toList, (w129045.w316726 (c i) (w142571.F (w253013 (I i)))).v818032 ∧
      (w129045.w316726 (c i) (w142571.F (w253013 (I i)))).w892331 (I i) := fun i _ =>
    w129045.w517027 (c i) (w675870 (I i)) (w142571.w861120 le_rfl)
  have hN : ∀ i ∈ s.toList, (w129045.w316726 (c i) (w142571.w747705 ⊤ (I i))).v818032 ∧
      (w129045.w316726 (c i) (w142571.w747705 ⊤ (I i))).w892331 (I i) := fun i _ =>
    w129045.w517027 (c i) (w497121 (I i)) (w142571.w566887 le_top)
  have w605006 := w129045.w485253 h.W I s.toList _ hnd hdis hT
  have w114542 := w129045.w485253 h.W I s.toList _ hnd hdis hN
  have eT : (w381257 s fun i => c i • (w036615.mk g (I i)).top h.W) =
      g • h.W.F (w142571.w849374 (s.toList.map fun i => w129045.w316726 (c i) (w142571.F (w253013 (I i))))) := by
    unfold w381257
    rw [show (fun i => c i • (w036615.mk g (I i)).top h.W) =
        fun i => g • h.W.F (w129045.w316726 (c i) (w142571.F (w253013 (I i)))) from
        funext fun i => w129045.v443867 h.W (c i) g (I i), w129045.w215059, w605006.2.2]
  have w240417 : (w381257 s fun i => c i • (w036615.mk g (I i)).v480196 h.W) =
      g • h.W.F (w142571.w849374 (s.toList.map fun i => w129045.w316726 (c i) (w142571.w747705 ⊤ (I i)))) := by
    unfold w381257
    rw [show (fun i => c i • (w036615.mk g (I i)).v480196 h.W) =
        fun i => g • h.W.F (w129045.w316726 (c i) (w142571.w747705 ⊤ (I i))) from
        funext fun i => w129045.v557855 h.W (c i) g (I i), w129045.w215059, w114542.2.2]
  rw [eT, w240417]
  unfold w560912.w880964
  simp only [w058570.v050755]
  rw [h.w925127 p, h.w925127 p, h.w576876 p _ w605006.1, h.w576876 p _ w114542.1, ← w058570.w648701,
    w129045.w869368 (h.A.res p.1.P) I s.toList _ _ hnd hdis hT hN
      (fun i _ => w129045.w945564 (h.A.res p.1.P) (c i) (I i)), w058570.w396783]

end w883580.Field.v690086.w993584.w334622

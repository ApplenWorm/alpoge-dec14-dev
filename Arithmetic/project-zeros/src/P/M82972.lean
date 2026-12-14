module

public import P.M26907
public import P.M19620
public import P.M74183
public import P.M81169

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w497097

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
  (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

theorem w075318 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) : Loc fun o => ((fun k => X k o), fun b => w698149 b o) := h.1

theorem w225230 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) : Loc fun o => fun k => R.w521003 X w698149 k o :=
  (R.w075318 h).comp fun v k => w251105 (w231743.w.v072991 1) (v.1 k) (-w136914 (w231743.w.v072991 1) (v.2 (R.w600635 k)))

theorem w118708 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) :
    Loc fun o => ((fun b => w909024 (w231743.w.v072991 1) (Q ^ R.r') (w231743.w.w623945 1 (w698149 b) o)), fun k => R.w521003 X w698149 k o) :=
  (R.w075318 h).comp fun v => ((fun b => w909024 (w231743.w.v072991 1) (Q ^ R.r') (w136914 (w231743.w.v072991 1) (v.2 b))),
    fun k => w251105 (w231743.w.v072991 1) (v.1 k) (-w136914 (w231743.w.v072991 1) (v.2 (R.w600635 k))))

theorem w831667 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) : (R.w350316 X w698149).v463997 = 0 :=
  w521195.v463997 (w386961 (R.w225230 h))

theorem w729125 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) : (R.w367924 X w698149).v463997 = 0 :=
  w521195.v463997 (w386961 (R.w118708 h))

end w920300.w497097

namespace w920300.w497097

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
  (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

theorem w124672 (w : w883580.Field.v690086.w178017 L) {ι : Type} (s : Finset ι) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, w521195 (y i)) : w521195 (w381257 s y) := by
  show w521195 ((s.toList.map y).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, w521195 (y i)) → w521195 ((l.map y).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      have := w.w175832
      exact w357961.w080701.w368836.w019281
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.w038301 w.tov166225.toExt).2.1 _ _ (hl i List.mem_cons_self)
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem w208513 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    [NeZero w231743.q] (h : R.w903134 X w698149) (k : R.w558414) : w369767 (X k) := by
  have h1 : w369767 (v908891 (fun o k => X k o) (fun o b => w698149 b o)) := h
  exact (w834876.1 (w063112.w812984 h1)).1 k

theorem w142080 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) (hT : ∀ k, w733139 w231743.w R.sc' R.w229224 R.B' w231743.w246276 (w342988 w231743.a₀ (R.S k)))
    (hA : w668408 w231743.w R.sc' w231743.w246276 w231743.q) : (R.w654339 X).v463997 = 0 := by
  have := w231743.w107780
  apply w521195.v463997
  exact w124672 w231743.w _ _ fun k _ => R.ℛ.w252960 (X k) (hT k) hA (R.w208513 h k)

end w920300.w497097

namespace w920300.w497097

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
  (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

theorem w174171 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    [NeZero w231743.q] (h : R.w903134 X w698149) (b : Fin w231743.I) : w369767 (w698149 b) := by
  have h1 : w369767 (v908891 (fun o k => X k o) (fun o b => w698149 b o)) := h
  exact (w834876.1 (w063112.w949131 h1)).1 b

theorem w713071 {X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q} {w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'}
    (h : R.w903134 X w698149) (h1 : 1 ≤ w231743.w246276) (h2 : w231743.w246276 ≤ R.sc'.n) (hA : w668408 w231743.w R.sc' w231743.w246276 R.q')
    (p : R.supp) (v : Fin w231743.I → w541013.w556548 L)
    (w573381 : ∀ b, (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) (v b)) : (R.w131330 p.1 p.2 v X w698149).v463997 = 0 := by
  have := w231743.w107780
  apply w521195.v463997
  refine (Ext.w038301 w231743.w.tov166225.toExt).2.1 _ _ ?_ ((w386961 (R.w225230 h)).smul _)
  refine w124672 w231743.w _ _ fun b _ => ?_
  have hT : w733139 w231743.w R.sc' R.w229224 R.B' w231743.w246276 ((R.L' p).w740982 (v b)) :=
    ⟨h1, h2, (R.L' p).g, (R.L' p).w654594, (R.L' p).w989337, (w573381 b).2.2.2.1⟩
  exact (R.ℛ.w252960 (w698149 b) hT hA (R.w174171 h b)).smul _

end w920300.w497097

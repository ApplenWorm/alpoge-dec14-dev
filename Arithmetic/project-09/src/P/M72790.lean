module

public import P.M67032

@[expose] public section

namespace w439130.V.w052580

open Primrec

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

private lemma w162605 {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).all (g a) :=
  (list_foldr (h := fun a p => g a p.1 && p.2) hf (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma w843348 {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).any (g a) :=
  (list_foldr (h := fun a p => g a p.1 || p.2) hf (const false)
    (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma w143155 {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).countP (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.2 + 1 else p.2) hf (const 0)
    (Primrec.cond (hg.comp fst (fst.comp snd)) (succ.comp (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma w220679 {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).filter (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.1 :: p.2 else p.2) hf (const [])
    (Primrec.cond (hg.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd) (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma w281316 [BEq β] [LawfulBEq β] : Primrec₂ fun a b : β => a == b := by
  classical
  exact (Primrec.eq.decide (α := β)).of_eq fun a b => by
    cases h : (a == b) <;> simp_all

private lemma w550085 [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.count b :=
  by
  have h : Primrec fun p : List β × β => p.1.countP fun x => x == p.2 :=
    w143155 fst ((w281316 (β := β)).comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))
  exact Primrec₂.mk (h.of_eq fun p => List.count_eq_countP.symm)

private lemma w074581 [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.contains b :=
  by
  have h : Primrec fun p : List β × β => p.1.any fun x => p.2 == x :=
    w843348 fst ((w281316 (β := β)).comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)
  refine Primrec₂.mk (h.of_eq fun ⟨l, b⟩ => ?_)
  induction l with
  | nil => simp
  | cons x l ih => cases h : b == x <;> simp_all

private lemma w797245 [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.erase b := by
  have h : Primrec fun p : List β × β => p.1.foldr
      (fun x q => (x :: q.1, bif x == p.2 then q.1 else x :: q.2)) (([] : List β), ([] : List β)) :=
    list_foldr fst (const ([], []))
      (pair (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd)))
        (Primrec.cond (w281316.comp (fst.comp snd) (snd.comp fst)) (fst.comp (snd.comp snd))
          (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd))))).to₂
  refine Primrec₂.mk ((snd.comp h).of_eq fun p => ?_)
  obtain ⟨l, b⟩ := p
  suffices l.foldr (fun x q => (x :: q.1, bif x == b then q.1 else x :: q.2)) ([], []) =
      (l, l.erase b) by simp only [this]
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons, ih, List.erase_cons]
    cases h : x == b <;> simp

private lemma w850332 : Primrec₂ fun (n : ℕ) (b : β) => List.replicate n b :=
  Primrec₂.mk <| (list_map (list_range.comp fst) (snd.comp₂ Primrec₂.left)).of_eq fun p => by
    simp [List.map_const']

private lemma w710039 [Inhabited β] [Inhabited γ] :
    Primrec₂ fun (l : List β) (m : List γ) => l.zip m := by
  have h : Primrec fun p : List β × List γ => (List.range (min p.1.length p.2.length)).map
      fun i => (p.1.getI i, p.2.getI i) :=
    list_map (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
      (pair (list_getI.comp (fst.comp fst) snd) (list_getI.comp (snd.comp fst) snd)).to₂
  refine Primrec₂.mk (h.of_eq fun p => ?_)
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_left _ _)),
      List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_right _ _))]

private lemma w535156 [Inhabited β] : Primrec fun l : List β => l.zipIdx :=
  (w710039.comp Primrec.id (list_range.comp list_length)).of_eq fun l => by
    simp [List.zipIdx_eq_zip_range', List.range_eq_range']

private lemma w917403 [Inhabited β] [Inhabited γ] {f : α → List β} {g : α → List γ}
    {h : α → β → γ → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec₂ fun a (p : β × γ) => h a p.1 p.2) :
    Primrec fun a => List.zipWith (h a) (f a) (g a) :=
  (list_map (w710039.comp hf hg) hh).of_eq fun a => by
    generalize f a = l
    generalize g a = m
    induction l generalizing m with
    | nil => simp
    | cons x l ih => cases m <;> simp [ih]

private lemma w587171 : Primrec fun L : List (List β) => L.sections :=
  (list_foldr (h := fun _ p => p.2.flatMap fun s => p.1.map fun b => b :: s) Primrec.id
    (const [[]]) (list_flatMap (snd.comp snd) (list_map (fst.comp (snd.comp fst))
      (list_cons.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))).to₂).to₂).of_eq fun L => by
    induction L with
    | nil => rfl
    | cons l L ih => simp only [id] at ih ⊢; simp_all [List.sections]

private lemma w311261 : Primrec₂ fun l m : List ℕ => l.isPerm m := by
  have h : Primrec₂ fun l m : List ℕ => (l ++ m).all fun x => l.count x == m.count x :=
    w162605 (list_append.comp fst snd) (w281316.comp₂
      (w550085.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
      (w550085.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right))
  refine h.of_eq fun l m => ?_
  rw [Bool.eq_iff_iff, List.isPerm_iff, List.perm_iff_count]
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro H a
    by_cases ha : a ∈ l ++ m
    · exact H a ha
    · simp only [List.mem_append, not_or] at ha
      rw [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]
  · exact fun H a _ => H a


private lemma w958322 :
    Primrec₂ fun m m' : Bool × List ℕ => (xor m.1 m'.1, m.2 ++ m'.2) :=
  Primrec₂.mk <| pair ((dom_bool₂ xor).comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (snd.comp fst) (snd.comp snd))

private lemma w730653 : Primrec₂ v107705.v121055 := by
  have h : Primrec fun p : v107705 × v107705 => p.1 ++ p.2.map fun m => (!m.1, m.2) :=
    list_append.comp fst (list_map snd (pair (Primrec.not.comp (fst.comp snd))
      (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma w526946 : Primrec₂ v107705.mul := by
  have h : Primrec fun p : v107705 × v107705 =>
      p.1.flatMap fun m => p.2.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2) :=
    list_flatMap fst (list_map (snd.comp fst) (w958322.comp (snd.comp fst) snd).to₂).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma w096108 : Primrec₂ v107705.v187407 := by
  have h : Primrec fun x : ℕ × v107705 =>
      x.2.flatMap fun m => List.replicate (m.2.count x.1) (m.1, m.2.erase x.1) :=
    list_flatMap snd (w850332.comp (w550085.comp (snd.comp snd) (fst.comp fst))
      (pair (fst.comp snd) (w797245.comp (snd.comp snd) (fst.comp fst)))).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma w738153 : Primrec₂ v107705.v580090 := by
  have h : Primrec fun x : List v107705 × List v107705 => (List.zipWith v107705.mul x.1 x.2).flatten :=
    list_flatten.comp (w917403 (h := fun _ => v107705.mul) fst snd
      (w526946.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma w911337 : Primrec v107705.v450230 := by
  have h : Primrec fun p : v107705 => p.all fun m =>
      p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2 :=
    w162605 .id (w281316.comp
      (w143155 fst (Primrec.and.comp (fst.comp snd)
        (w311261.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)
      (w143155 fst (Primrec.and.comp (Primrec.not.comp (fst.comp snd))
        (w311261.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)).to₂
  exact h.of_eq fun _ => rfl

private lemma w480413 : Primrec fun x : ℕ × List ℕ × v107705 => x.2.2.w692196 x.1 x.2.1 := by
  have h : Primrec fun x : ℕ × List ℕ × v107705 =>
      x.2.2.all fun m => m.2.all fun i => decide (i < x.1) || x.2.1.contains i :=
    w162605 (snd.comp snd) (w162605 (snd.comp snd) (Primrec.or.comp
      (nat_lt.decide.comp snd (fst.comp (fst.comp fst)))
      (w074581.comp (fst.comp (snd.comp (fst.comp fst))) snd)).to₂).to₂
  exact h.of_eq fun _ => rfl

private lemma w376217 : Primrec₂ v107705.v551558 := by
  have h : Primrec fun x : ℕ × v107705 => x.2.w692196 x.1 [] && !x.2.v450230 :=
    Primrec.and.comp (w480413.comp (pair fst (pair (const []) snd)))
      (Primrec.not.comp (w911337.comp snd))
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma w767975 : Primrec₂ v107705.v730958 := by
  have h : Primrec fun x : ℕ × List v107705 => (false, List.replicate x.2.length x.1) ::
      x.2.zipIdx.flatMap fun c => c.1.map fun m =>
        (m.1, m.2.filter (fun i => decide (i < x.1)) ++ List.replicate c.2 x.1) :=
    list_cons.comp (pair (const false) (w850332.comp (list_length.comp snd) fst))
      (list_flatMap (w535156.comp snd) (list_map (fst.comp snd) (pair (fst.comp snd)
        (list_append.comp
          (w220679 (snd.comp snd)
            (nat_lt.decide.comp snd (fst.comp (fst.comp (fst.comp fst)))).to₂)
          (w850332.comp (snd.comp (snd.comp fst)) (fst.comp (fst.comp fst))))).to₂).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private instance w689249 : Primcodable w659906 := inferInstance

private instance w546826 : Primcodable w706430 := inferInstance

private lemma w032787 : Primrec w659906.w083519 :=
  (list_append.comp fst (fst.comp snd)).of_eq fun _ => rfl

private lemma w514147 : Primrec fun x : w659906 × ℕ × ℕ => x.1.v022429 x.2.1 x.2.2 := by
  have w165243 : Primrec fun x : w659906 × ℕ × ℕ => x.1.2.1 := fst.comp (snd.comp fst)
  have w855738 : Primrec fun x : w659906 × ℕ × ℕ => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have pj : Primrec fun x : w659906 × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have pt : Primrec fun x : w659906 × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have w605533 : Primrec fun x : w659906 × ℕ × ℕ => x.1.w083519 := w032787.comp fst
  have pa : Primrec fun x : w659906 × ℕ × ℕ => x.2.1 := fst.comp snd
  have w069785 : Primrec fun x : w659906 × ℕ × ℕ => x.2.2 := snd.comp snd
  have c1 : Primrec fun x : w659906 × ℕ × ℕ => x.1.1.length + x.2.1 == x.2.2 :=
    w281316.comp (nat_add.comp (list_length.comp (fst.comp fst)) pa) w069785
  have c2 : Primrec fun x : w659906 × ℕ × ℕ => x.1.2.2.1.length == x.1.2.1.length :=
    w281316.comp (list_length.comp w855738) (list_length.comp w165243)
  have w915672 : Primrec fun x : w659906 × ℕ × ℕ => x.1.2.2.2.1.length == x.1.2.1.length :=
    w281316.comp (list_length.comp pj) (list_length.comp w165243)
  have w905775 : Primrec fun x : w659906 × ℕ × ℕ => x.1.2.2.2.2.length == x.2.2 + 1 :=
    w281316.comp (list_length.comp pt) (succ.comp w069785)
  have w383179 : Primrec fun x : w659906 × ℕ × ℕ =>
      x.1.w083519.all fun i => decide (x.2.2 < i) && x.1.w083519.count i == 1 :=
    w162605 w605533 (Primrec.and.comp (nat_lt.decide.comp (w069785.comp fst) snd)
      (w281316.comp (w550085.comp (w605533.comp fst) snd) (const 1))).to₂
  have w550517 : Primrec fun x : w659906 × ℕ × ℕ => x.1.2.2.1.all (v107705.w692196 x.2.1 x.1.w083519) :=
    w162605 w855738 (w480413.comp (pair (pa.comp fst) (pair (w605533.comp fst) snd))).to₂
  have w548892 : Primrec fun x : w659906 × ℕ × ℕ =>
      x.1.2.2.2.1.all fun c => c.all (v107705.w692196 x.2.1 x.1.w083519) :=
    w162605 pj (w162605 snd (w480413.comp
      (pair (pa.comp (fst.comp fst)) (pair (w605533.comp (fst.comp fst)) snd))).to₂).to₂
  have w421463 : Primrec fun x : w659906 × ℕ × ℕ => x.1.2.2.2.2.all fun t =>
      x.1.w083519.contains t.1 && x.1.w083519.contains t.2.1 && x.1.w083519.contains t.2.2 :=
    w162605 pt (Primrec.and.comp (Primrec.and.comp
      (w074581.comp (w605533.comp fst) (fst.comp snd))
      (w074581.comp (w605533.comp fst) (fst.comp (snd.comp snd))))
      (w074581.comp (w605533.comp fst) (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) w915672) w905775) w383179) w550517) w548892) w421463).of_eq
    fun _ => rfl

private lemma w436286 : Primrec w659906.w910599 := by
  have w165243 : Primrec fun C : w659906 => C.2.1 := fst.comp snd
  have w855738 : Primrec fun C : w659906 => C.2.2.1 := fst.comp (snd.comp snd)
  have pj : Primrec fun C : w659906 => C.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have pt : Primrec fun C : w659906 => C.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hA : Primrec fun C : w659906 =>
      C.w083519.map fun i => ([(false, [i, i + 1]), (true, [])] : v107705) :=
    list_map w032787 (list_cons.comp (pair (const false)
      (list_cons.comp snd (list_cons.comp (succ.comp snd) (const []))))
      (const [(true, [])])).to₂
  have hD : Primrec fun C : w659906 =>
      C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
        (v107705.v580090 (C.2.1.map fun l => r.1.v187407 l) c.1).v121055
          (if r.2 = c.2 then [(false, [])] else []) :=
    list_flatMap (w535156.comp w855738) (list_map (w535156.comp (pj.comp fst))
      (w730653.comp
        (w738153.comp (list_map (w165243.comp (fst.comp fst))
          (w096108.comp snd (fst.comp (snd.comp (fst.comp fst)))).to₂) (fst.comp snd))
        (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (snd.comp snd))
          (const [(false, [])]) (const []))).to₂).to₂
  have hE : Primrec fun C : w659906 => C.2.2.2.2.zipIdx.map fun t =>
      ([(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])] : v107705) :=
    list_map (w535156.comp pt) (list_cons.comp
      (pair (const false) (list_cons.comp (fst.comp (snd.comp (fst.comp snd)))
        (list_cons.comp (snd.comp snd) (const []))))
      (list_cons.comp (pair (const true) (list_cons.comp (fst.comp (fst.comp snd)) (const [])))
        (list_cons.comp (pair (const false)
          (list_cons.comp (snd.comp (snd.comp (fst.comp snd))) (const []))) (const [])))).to₂
  exact (list_append.comp (list_append.comp (list_append.comp hA w855738) hD) hE).of_eq fun _ => rfl

private lemma w362592 : Primrec fun x : w706430 × ℕ => x.1.equations x.2 := by
  have h : Primrec fun x : w706430 × ℕ => x.1.1 :: x.1.2.1.zipIdx.map fun d =>
      (d.1.1.mul [(false, [x.2 + 1 + d.2])]).v121055 d.1.2 :=
    list_cons.comp (fst.comp fst) (list_map (w535156.comp (fst.comp (snd.comp fst)))
      (w730653.comp (w526946.comp (fst.comp (fst.comp snd))
        (list_cons.comp (pair (const false) (list_cons.comp
          (nat_add.comp (succ.comp (snd.comp fst)) (snd.comp snd)) (const []))) (const [])))
        (snd.comp (fst.comp snd))).to₂)
  exact h.of_eq fun _ => rfl

private lemma w178034 : Primrec w706430.w694849 := by
  have h : Primrec fun P : w706430 => (P.2.2.1.map fun C => C.w083519.map (· + 1)).sections :=
    w587171.comp (list_map (fst.comp (snd.comp snd))
      (list_map (w032787.comp snd) (succ.comp snd).to₂).to₂)
  exact h.of_eq fun _ => rfl

private lemma w147585 : Primrec w706430.w910599 := by
  have h : Primrec fun P : w706430 => P.2.2.1.flatMap w659906.w910599 ++
      P.2.2.2.1.map fun c => c.1.v121055 c.2 :=
    list_append.comp (list_flatMap (fst.comp (snd.comp snd)) (w436286.comp snd).to₂)
      (list_map (fst.comp (snd.comp (snd.comp snd)))
        (w730653.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact h.of_eq fun _ => rfl

private lemma w813040 : Primrec fun x : w706430 × ℕ × ℕ => x.1.check x.2.1 x.2.2 := by
  have pa : Primrec fun x : w706430 × ℕ × ℕ => x.2.1 := fst.comp snd
  have w069785 : Primrec fun x : w706430 × ℕ × ℕ => x.2.2 := snd.comp snd
  have pE : Primrec fun x : w706430 × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have w132485 : Primrec fun x : w706430 × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have w919333 : Primrec fun x : w706430 × ℕ × ℕ => x.1.w694849 := w178034.comp fst
  have w066048 : Primrec fun x : w706430 × ℕ × ℕ => x.1.w910599 := w147585.comp fst
  have d1 : Primrec fun x : w706430 × ℕ × ℕ => x.1.1.w692196 (x.2.2 + 1) [] :=
    w480413.comp (pair (succ.comp w069785) (pair (const []) (fst.comp fst)))
  have d2 : Primrec fun x : w706430 × ℕ × ℕ =>
      x.1.2.1.all fun d => d.1.v551558 x.2.2 && d.2.w692196 (x.2.2 + 1) [] :=
    w162605 (fst.comp (snd.comp fst)) (Primrec.and.comp
      (w376217.comp (w069785.comp fst) (fst.comp snd))
      (w480413.comp (pair (succ.comp (w069785.comp fst)) (pair (const []) (snd.comp snd))))).to₂
  have d3 : Primrec fun x : w706430 × ℕ × ℕ => x.1.2.2.1.all (·.v022429 x.2.1 x.2.2) :=
    w162605 (fst.comp (snd.comp (snd.comp fst)))
      (w514147.comp (pair snd (pair (pa.comp fst) (w069785.comp fst)))).to₂
  have w485701 : Primrec fun x : w706430 × ℕ × ℕ => x.1.2.2.2.1.length == x.1.w694849.length :=
    w281316.comp (list_length.comp pE) (list_length.comp w919333)
  have w531433 : Primrec fun x : w706430 × ℕ × ℕ => (x.1.2.2.2.1.zip x.1.w694849).all fun c =>
      c.1.1.v551558 x.2.1 && c.1.2.w692196 x.2.1 c.2 && c.1.2.all fun m => m.2.any (x.2.1 ≤ ·) :=
    w162605 (w710039.comp pE w919333) (Primrec.and.comp (Primrec.and.comp
      (w376217.comp (pa.comp fst) (fst.comp (fst.comp snd)))
      (w480413.comp (pair (pa.comp fst) (pair (snd.comp snd) (snd.comp (fst.comp snd))))))
      (w162605 (snd.comp (fst.comp snd)) (w843348 (snd.comp snd)
        (nat_le.decide.comp (pa.comp (fst.comp (fst.comp fst))) snd).to₂).to₂)).to₂
  have w644158 : Primrec fun x : w706430 × ℕ × ℕ => x.1.2.2.2.2.length == x.1.w910599.length :=
    w281316.comp (list_length.comp w132485) (list_length.comp w066048)
  have w933416 : Primrec fun x : w706430 × ℕ × ℕ => (x.1.2.2.2.2.zip x.1.w910599).all fun q =>
      q.1.1.v551558 x.2.2 &&
        ((q.1.1.mul q.2).v121055 (v107705.v580090 q.1.2 (x.1.equations x.2.2))).v450230 :=
    w162605 (w710039.comp w132485 w066048) (Primrec.and.comp
      (w376217.comp (w069785.comp fst) (fst.comp (fst.comp snd)))
      (w911337.comp (w730653.comp (w526946.comp (fst.comp (fst.comp snd))
        (snd.comp snd)) (w738153.comp (snd.comp (fst.comp snd))
          (w362592.comp (pair (fst.comp fst) (w069785.comp fst))))))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp d1 d2) d3) w485701) w531433) w644158) w933416).of_eq fun _ => rfl

private lemma w742991 : Primrec₂ w058978 := by
  have p1 : Primrec fun x : (ℕ × ℕ × List v107705) × List w706430 => x.1.1 := fst.comp fst
  have w069785 : Primrec fun x : (ℕ × ℕ × List v107705) × List w706430 => x.1.1 + x.1.2.1 :=
    nat_add.comp p1 (fst.comp (snd.comp fst))
  have h : Primrec fun x : (ℕ × ℕ × List v107705) × List w706430 =>
      ((v107705.v730958 (x.1.1 + x.1.2.1) x.1.2.2).v121055
        (x.2.foldr (fun P q => P.1.mul q) [(false, [])])).v450230 &&
        x.2.all (·.check x.1.1 (x.1.1 + x.1.2.1)) :=
    Primrec.and.comp (w911337.comp (w730653.comp
      (w767975.comp w069785 (snd.comp (snd.comp fst)))
      (list_foldr snd (const [(false, [])])
        (w526946.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂)))
      (w162605 snd (w813040.comp (pair snd (pair (p1.comp fst) (w069785.comp fst)))).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

theorem w946975 : w074463 := by
  have h := option_casesOn (Primrec.decode (α := ℕ × ℕ × List v107705) |>.comp fst) (const true)
    (option_casesOn (Primrec.decode₂ (α := List w706430) |>.comp (snd.comp fst)) (const false)
      (w742991.comp (snd.comp fst) snd).to₂).to₂
  refine Primrec₂.mk (h.of_eq fun x => ?_)
  unfold w030219
  dsimp only
  cases (Encodable.decode x.1 : Option (ℕ × ℕ × List v107705)) <;>
    cases Encodable.decode₂ (List w706430) x.2 <;> rfl

end w439130.V.w052580

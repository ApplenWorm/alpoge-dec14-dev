module

public import P.M17294

@[expose] public section

noncomputable section
namespace w357961
namespace w359708
variable {N : Type} [w855532 N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem w947243 {ω ω' : v257026 N} : w253013 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem w741378 {ω ω' : v257026 N} : v187697 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem w581793 (h : I ⊆ I') : w253013 I' ≤ w253013 I :=
  fun _ _ hw => w947243.2 fun n hn => w947243.1 hw n (h hn)

omit [DecidableEq N] in
theorem w244883 (h : I ⊆ I') : v187697 I ≤ v187697 I' :=
  fun _ _ hw => w741378.2 fun n hn => w741378.1 hw n fun hI => hn (h hI)

theorem w009135 : v187697 I ≤ w253013 (I' \ I) :=
  fun _ _ hw => w947243.2 fun n hn => w741378.1 hw n (Finset.mem_sdiff.1 hn).2

theorem w852322 : w253013 (I' \ I) ⊓ v187697 I' ≤ v187697 I := fun _ _ hw =>
  w741378.2 fun n hn => if hn' : n ∈ I' then w947243.1 hw.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
    else w741378.1 hw.2 n hn'

theorem w423538 {x : w142571 N} (hx : x.w892331 I) (h : I ⊆ I') : x.w892331 I' :=
  { hx with
    pos t ht := (w581793 h).trans (hx.pos t ht)
    neg t ht := by
      have e := hx.neg t ht
      have hoff : x t ≤ v187697 I := e.trans_le inf_le_right
      refine le_antisymm (le_inf le_sup_left (hoff.trans (w244883 h)))
        ((le_inf ?_ ?_).trans_eq e.symm)
      · exact inf_le_left.trans (sup_le_sup_left (w581793 h) _)
      · exact (inf_le_inf_right _ (sup_le (hoff.trans w009135)
          (w581793 Finset.sdiff_subset))).trans w852322 }

omit [DecidableEq N] in
theorem w880906 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (h : I ⊆ I') :
    Renaming g I' :=
  ⟨fun ω => w244883 h (hg.1 ω), fun ω ω' hw => w947243.2 fun n hn =>
    (em (n ∈ I)).elim (fun hI => w947243.1 (hg.2 ω ω' (w581793 h hw)) n hI) fun hI =>
    (w741378.1 (hg.1 ω) n hI).trans ((w947243.1 hw n hn).trans (w741378.1 (hg.1 ω') n hI).symm)⟩

omit [DecidableEq N] in
theorem w863001 {g : Equiv.Perm (v257026 N)} {Y : v973332 N} {a b : v257026 N} :
    v973332.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem w800762 (g : Equiv.Perm (v257026 N)) (Y : v973332 N) :
    v973332.move g.symm (v973332.move g Y) = Y :=
  Setoid.ext fun _ _ => by simp [w863001]

omit [DecidableEq N] in
theorem w312022 (g : Equiv.Perm (v257026 N)) : Monotone (v973332.move g) :=
  fun _ _ h _ _ hab => h hab

def w627128 (g : Equiv.Perm (v257026 N)) : v973332 N ≃o v973332 N :=
  Equiv.toOrderIso ⟨v973332.move g, v973332.move g.symm, w800762 g, w800762 g.symm⟩
    (w312022 g) (w312022 g.symm)

omit [DecidableEq N] in
theorem w335101 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    w627128 g (w253013 I) = w253013 I :=
  Setoid.ext fun a b => ⟨fun h => by simpa using hg.2 (g.symm a) (g.symm b) h, hg'.2 a b⟩

omit [DecidableEq N] in
theorem w719336 {g : Equiv.Perm (v257026 N)} (hg' : Renaming g.symm I) :
    w627128 g (v187697 I) = v187697 I :=
  Setoid.ext fun a b => ⟨fun h => Eq.trans (hg'.1 a).symm (Eq.trans h (hg'.1 b)),
    fun h => Eq.trans (hg'.1 a) (Eq.trans h (hg'.1 b).symm)⟩

omit [DecidableEq N] in
theorem w887638 {x : w142571 N} (hx : x.w892331 I) {g : Equiv.Perm (v257026 N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).w892331 I where
  mono := (w312022 g).comp hx.mono
  finite := (hx.finite.image _).subset (Set.range_comp (v973332.move g) x).le
  left t := (hx.left t).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => congrArg (v973332.move g) (h s hs)⟩
  low := hx.low.imp fun _ ht => (congrArg (w627128 g) ht).trans (w627128 g).map_bot
  high := hx.high.imp fun _ ht => (congrArg (w627128 g) ht).trans (w627128 g).map_top
  pos t ht := (w335101 hg hg').symm.le.trans ((w627128 g).monotone (hx.pos t ht))
  neg t ht := by
    have e := congrArg (w627128 g) (hx.neg t ht)
    simp only [w142571.v377247, OrderIso.map_inf, OrderIso.map_sup, w335101 hg hg',
      w719336 hg'] at e
    exact e

theorem w857569 {x : w142571 N} (hx : x.v818032) {g : Equiv.Perm (v257026 N)} (hg : w663204 g)
    (hg' : w663204 g.symm) : (x.move g).v818032 := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨J, w513829⟩ := hg
  obtain ⟨K, hK⟩ := hg'
  refine ⟨I ∪ J ∪ K, w887638 (w423538 hI ?_) (w880906 w513829 ?_) (w880906 hK ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem w033992 : w253013 (∅ : Finset N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => w947243.2 fun n hn => by simp at hn

omit [DecidableEq N] in
theorem w353080 : v187697 (∅ : Finset N) = ⊥ :=
  eq_bot_iff.2 fun _ _ h => funext fun n => w741378.1 h n (by simp)

omit [DecidableEq N] in
theorem v036177 (t : ℝ) : (w142571.v665726 : w142571 N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [w142571.v665726, w142571.F]

omit [DecidableEq N] in
theorem w413883 : (w142571.v665726 : w142571 N).w892331 ∅ where
  mono s t hst := by
    rw [v036177, v036177]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := (Set.toFinite ({⊥, ⊤} : Set (v973332 N))).subset
    (Set.range_subset_iff.2 fun t => by rw [v036177]; split_ifs <;> simp)
  left t := by
    by_cases ht : t ≤ 0
    · exact ⟨1, one_pos, fun s hs => by simp [v036177, hs.2.trans ht, ht]⟩
    · exact ⟨t, not_le.1 ht, fun s hs => by simp [v036177, ht, show ¬s ≤ 0 by linarith [hs.1]]⟩
  low := ⟨0, by simp [v036177]⟩
  high := ⟨1, by simp [v036177]⟩
  pos t ht := by simp [v973332.w662836, v036177, not_le.2 ht]
  neg t ht := by simp [w142571.v377247, v036177, ht, w353080]

end w359708
end w357961

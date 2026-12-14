module

public import P.M17294

@[expose] public section

noncomputable section
namespace w357961
namespace w359708
variable {N : Type} [w855532 N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem w947243 {ω ω' : v257026 N} : w253013 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem w741378 {ω ω' : v257026 N} : v187697 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem w581793 (h : I ⊆ I') : w253013 I' ≤ w253013 I :=
  fun _ _ e => w947243.2 fun n hn => w947243.1 e n (h hn)

omit [DecidableEq N] in
theorem w244883 (h : I ⊆ I') : v187697 I ≤ v187697 I' :=
  fun _ _ e => w741378.2 fun n hn => w741378.1 e n fun hn' => hn (h hn')

theorem w009135 : v187697 I ≤ w253013 (I' \ I) :=
  fun _ _ e => w947243.2 fun n hn => w741378.1 e n (Finset.mem_sdiff.1 hn).2

theorem w852322 : w253013 (I' \ I) ⊓ v187697 I' ≤ v187697 I := by
  intro ω ω' e
  refine w741378.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact w947243.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact w741378.1 e.2 n hn'

theorem w423538 {x : w142571 N} (hx : x.w892331 I) (h : I ⊆ I') : x.w892331 I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (w581793 h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ v187697 I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (w244883 h))) ?_
    have h₁ : x.v377247 I' t ≤ x.v377247 I t := sup_le_sup_left (w581793 h) _
    have h₂ : x.v377247 I' t ≤ w253013 (I' \ I) :=
      sup_le (hoff.trans w009135) (w581793 Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans w852322)

omit [DecidableEq N] in
theorem w880906 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => w244883 h (hg.1 ω), fun ω ω' e => w947243.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact w947243.1 (hg.2 ω ω' (w581793 h e)) n hn'
  · rw [w741378.1 (hg.1 ω) n hn', w741378.1 (hg.1 ω') n hn', w947243.1 e n hn]

omit [DecidableEq N] in
theorem w863001 {g : Equiv.Perm (v257026 N)} {Y : v973332 N} {a b : v257026 N} :
    v973332.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem w800762 (g : Equiv.Perm (v257026 N)) (Y : v973332 N) : v973332.move g.symm (v973332.move g Y) = Y := by
  ext a b
  rw [w863001, w863001, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem w312022 (g : Equiv.Perm (v257026 N)) : Monotone (v973332.move g) := fun _ _ h _ _ e => h e

def w627128 (g : Equiv.Perm (v257026 N)) : v973332 N ≃o v973332 N :=
  Equiv.toOrderIso ⟨v973332.move g, v973332.move g.symm, w800762 g, w800762 g.symm⟩
    (w312022 g) (w312022 g.symm)

omit [DecidableEq N] in
theorem w335101 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    w627128 g (w253013 I) = w253013 I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem w719336 {g : Equiv.Perm (v257026 N)} (hg' : Renaming g.symm I) : w627128 g (v187697 I) = v187697 I := by
  ext a b
  exact ⟨fun e => (v187697 I).trans ((v187697 I).symm (hg'.1 a)) ((v187697 I).trans e (hg'.1 b)),
    fun e => (v187697 I).trans (hg'.1 a) ((v187697 I).trans e ((v187697 I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem w887638 {x : w142571 N} (hx : x.w892331 I) {g : Equiv.Perm (v257026 N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).w892331 I where
  mono := (w627128 g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (w627128 g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (v973332.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (w627128 g) h).trans (w627128 g).map_bot
  high := hx.high.imp fun _ h => (congrArg (w627128 g) h).trans (w627128 g).map_top
  pos t ht := (w335101 hg hg').ge.trans ((w627128 g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (w627128 g) (hx.neg t ht)
    rwa [w142571.v377247, map_inf, map_sup, w335101 hg hg', w719336 hg'] at this

theorem w857569 {x : w142571 N} (hx : x.v818032) {g : Equiv.Perm (v257026 N)} (hg : w663204 g)
    (hg' : w663204 g.symm) : (x.move g).v818032 := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', w887638 (w423538 hx ?_) (w880906 hg ?_) (w880906 hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem w033992 : w253013 (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => w947243.2 (by simp)

omit [DecidableEq N] in
theorem w353080 : v187697 (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => w741378.1 e n (by simp)

omit [DecidableEq N] in
theorem v036177 (t : ℝ) : (w142571.v665726 : w142571 N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [w142571.v665726, w142571.F]

omit [DecidableEq N] in
theorem w413883 : (w142571.v665726 : w142571 N).w892331 ∅ where
  mono s t h := by
    rw [v036177, v036177]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [v036177]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [v036177, v036177, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [v036177, v036177, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [v036177]⟩
  high := ⟨1, by simp [v036177]⟩
  pos t ht := by rw [v973332.w662836, v036177, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [w353080, v036177, ite_eq_left ht, inf_bot_eq]

end w359708
end w357961

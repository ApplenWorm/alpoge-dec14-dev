module

public import P.M12953

@[expose] public section

noncomputable section
namespace w357961.w225091
open w359708
set_option linter.unusedSectionVars false
variable {N : Type} [w855532 N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (v257026 N)}

abbrev w304746 (I : Finset N) : Type := (n : I) → Fin (w855532.size (n : N))

def v243971 (I : Finset N) (ω : v257026 N) : w304746 I := fun n => ω n

def v558136 (I : Finset N) (ω : v257026 N) (a : w304746 I) : v257026 N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem w136442 {ω ω' : v257026 N} : w253013 I ω ω' ↔ v243971 I ω = v243971 I ω' := Iff.rfl

theorem w822478 (ω : v257026 N) (a : w304746 I) : v243971 I (v558136 I ω a) = a :=
  funext fun n => by simp [v243971, v558136]

theorem w769192 (ω : v257026 N) (a : w304746 I) : v187697 I (v558136 I ω a) ω :=
  w741378.2 fun n hn => by simp [v558136, hn]

theorem w641786 (a : w304746 I) : v243971 I (v973109 I a) = a :=
  funext fun n => by simp [v243971, v973109]

theorem w487748 (a b : w304746 I) : v187697 I (v973109 I a) (v973109 I b) :=
  w741378.2 fun n hn => by simp [v973109, hn]

theorem w503545 (ω : v257026 N) : w253013 I (v973109 I (v243971 I ω)) ω :=
  w136442.2 (w641786 _)

theorem w579854 {ω ω' : v257026 N} (h : w253013 I ω ω') (h' : v187697 I ω ω') : ω = ω' := by
  funext n
  by_cases hn : n ∈ I
  exacts [w947243.1 h n hn, w741378.1 h' n hn]

theorem w963656 (hd : Disjoint I I') : v187697 I ≤ w253013 I' :=
  fun _ _ e => w947243.2 fun n hn => w741378.1 e n (Finset.disjoint_right.1 hd hn)

def v200859 (I : Finset N) (g : Equiv.Perm (v257026 N)) (a : w304746 I) : w304746 I :=
  v243971 I (g (v973109 I a))

theorem v523710 (hg : Renaming g I) (ω : v257026 N) : v243971 I (g ω) = v200859 I g (v243971 I ω) :=
  (hg.2 _ _ (w503545 ω)).symm

theorem w193431 (hg : Renaming g I) : Function.Injective (v200859 I g) := by
  intro a b e
  have hoff : v187697 I (g (v973109 I a)) (g (v973109 I b)) :=
    (v187697 I).trans (hg.1 _) ((v187697 I).trans (w487748 a b) ((v187697 I).symm (hg.1 _)))
  have := g.injective (w579854 (w136442.2 e) hoff)
  rw [← w641786 a, this, w641786]

theorem w651518 {g' : Equiv.Perm (v257026 N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : v200859 I g = v200859 I g') : g = g' := by
  ext1 ω
  refine w579854 (w136442.2 ?_) ((v187697 I).trans (hg.1 ω) ((v187697 I).symm (hg'.1 ω)))
  rw [v523710 hg, v523710 hg', e]

theorem w956492 (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => w193431 hg ?_⟩
  · simpa using (v187697 I).symm (hg.1 (g.symm ω))
  · change v200859 I g (v243971 I _) = v200859 I g (v243971 I _)
    rw [← v523710 hg, ← v523710 hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e

def w067841 (hg : Renaming g I) : Equiv.Perm (w304746 I) :=
  Equiv.ofBijective (v200859 I g) (w193431 hg).bijective_of_finite

theorem w590466 (hg : Renaming g I) (a : w304746 I) :
    w253013 I (v973109 I (w067841 hg a)) (g (v973109 I a)) := w503545 _

theorem w669940 (e : Equiv.Perm (w304746 I)) (ω : v257026 N) :
    v558136 I (v558136 I ω (e (v243971 I ω))) (e.symm (v243971 I (v558136 I ω (e (v243971 I ω))))) = ω := by
  refine w579854 (I := I) (w136442.2 ?_) ((v187697 I).trans (w769192 _ _) (w769192 _ _))
  rw [w822478, w822478, e.symm_apply_apply]

def w801856 (I : Finset N) (e : Equiv.Perm (w304746 I)) : Equiv.Perm (v257026 N) where
  toFun ω := v558136 I ω (e (v243971 I ω))
  invFun ω := v558136 I ω (e.symm (v243971 I ω))
  left_inv := w669940 e
  right_inv := w669940 e.symm

theorem w836744 (e : Equiv.Perm (w304746 I)) (ω : v257026 N) :
    v243971 I (w801856 I e ω) = e (v243971 I ω) := w822478 _ _

theorem w458779 (e : Equiv.Perm (w304746 I)) : Renaming (w801856 I e) I := by
  refine ⟨fun ω => w769192 _ _, fun ω ω' h => w136442.2 ?_⟩
  rw [w836744, w836744, w136442.1 h]

theorem w381547 {Y : v973332 N} (hY : Y.w662836 I) {a a' b b' : v257026 N} (ha : w253013 I a a') (hb : w253013 I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩

theorem w351074 (hg : Renaming g I) {Y : v973332 N} (hY : Y.w662836 I) : w536605 I (Y.move g) = w536605 I Y := by
  classical
  have hg' := w956492 hg
  unfold w536605
  refine Fintype.expect_equiv (w067841 hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (w067841 hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (w381547 hY (w590466 hg' a) (w590466 hg' b)).symm

theorem w668617 {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a : α) : {b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩

end w357961.w225091

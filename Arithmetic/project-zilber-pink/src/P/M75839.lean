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
  funext fun n => dite_eq_left n.2

theorem w769192 (ω : v257026 N) (a : w304746 I) : v187697 I (v558136 I ω a) ω :=
  w741378.2 fun _ hn => dite_eq_right hn

theorem w641786 (a : w304746 I) : v243971 I (v973109 I a) = a :=
  funext fun n => dite_eq_left n.2

theorem w487748 (a b : w304746 I) : v187697 I (v973109 I a) (v973109 I b) :=
  w741378.2 fun _ hn => by simp [v973109, hn]

theorem w503545 (ω : v257026 N) : w253013 I (v973109 I (v243971 I ω)) ω :=
  w947243.2 fun _ hn => dite_eq_left hn

theorem w579854 {ω ω' : v257026 N} (h : w253013 I ω ω') (h' : v187697 I ω ω') : ω = ω' :=
  funext fun n => if hn : n ∈ I then w947243.1 h n hn else w741378.1 h' n hn

theorem w963656 (hd : Disjoint I I') : v187697 I ≤ w253013 I' :=
  fun _ _ e => w947243.2 fun n hn => w741378.1 e n (Finset.disjoint_right.1 hd hn)

def v200859 (I : Finset N) (g : Equiv.Perm (v257026 N)) (a : w304746 I) : w304746 I :=
  v243971 I (g (v973109 I a))

theorem v523710 (hg : Renaming g I) (ω : v257026 N) : v243971 I (g ω) = v200859 I g (v243971 I ω) :=
  w136442.1 (hg.2 _ _ ((w253013 I).symm (w503545 ω)))

theorem w193431 (hg : Renaming g I) : Function.Injective (v200859 I g) := by
  intro a b e
  have hoff : v187697 I (g (v973109 I a)) (g (v973109 I b)) :=
    (v187697 I).trans (hg.1 _) ((v187697 I).trans (w487748 a b) ((v187697 I).symm (hg.1 _)))
  have := g.injective (w579854 (w136442.2 e) hoff)
  rw [← w641786 a, ← w641786 b, this]

theorem w651518 {g' : Equiv.Perm (v257026 N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : v200859 I g = v200859 I g') : g = g' :=
  Equiv.ext fun ω => w579854
    (w136442.2 (by rw [v523710 hg, v523710 hg', e]))
    ((v187697 I).trans (hg.1 ω) ((v187697 I).symm (hg'.1 ω)))

theorem w956492 (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => (v187697 I).symm (by simpa using hg.1 (g.symm ω)), fun ω ω' e => ?_⟩
  refine w136442.2 (w193431 hg ?_)
  rw [← v523710 hg, ← v523710 hg, g.apply_symm_apply, g.apply_symm_apply]
  exact w136442.1 e

def w067841 (hg : Renaming g I) : Equiv.Perm (w304746 I) :=
  Equiv.ofBijective (v200859 I g) (w193431 hg).bijective_of_finite

theorem w590466 (hg : Renaming g I) (a : w304746 I) :
    w253013 I (v973109 I (w067841 hg a)) (g (v973109 I a)) :=
  w136442.2 (w641786 _)

theorem w669940 (e : Equiv.Perm (w304746 I)) (ω : v257026 N) :
    v558136 I (v558136 I ω (e (v243971 I ω))) (e.symm (v243971 I (v558136 I ω (e (v243971 I ω))))) = ω := by
  rw [w822478, Equiv.symm_apply_apply]
  funext n
  simp only [v558136, v243971]
  split_ifs <;> rfl

def w801856 (I : Finset N) (e : Equiv.Perm (w304746 I)) : Equiv.Perm (v257026 N) where
  toFun ω := v558136 I ω (e (v243971 I ω))
  invFun ω := v558136 I ω (e.symm (v243971 I ω))
  left_inv := w669940 e
  right_inv := w669940 e.symm

theorem w836744 (e : Equiv.Perm (w304746 I)) (ω : v257026 N) :
    v243971 I (w801856 I e ω) = e (v243971 I ω) :=
  w822478 ω _

theorem w458779 (e : Equiv.Perm (w304746 I)) : Renaming (w801856 I e) I :=
  ⟨fun ω => w769192 ω _, fun ω ω' h => w136442.2 (by
    rw [w836744, w836744, w136442.1 h])⟩

theorem w381547 {Y : v973332 N} (hY : Y.w662836 I) {a a' b b' : v257026 N} (ha : w253013 I a a') (hb : w253013 I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun h => Y.trans (Y.symm (hY ha)) (Y.trans h (hY hb)),
    fun h => Y.trans (hY ha) (Y.trans h (Y.symm (hY hb)))⟩

theorem w351074 (hg : Renaming g I) {Y : v973332 N} (hY : Y.w662836 I) : w536605 I (Y.move g) = w536605 I Y := by
  set σ := w067841 (w956492 hg)
  have key : ∀ a b, Y.move g (v973109 I a) (v973109 I b) ↔ Y (v973109 I (σ a)) (v973109 I (σ b)) :=
    fun a b => w381547 hY ((w253013 I).symm (w590466 _ a))
      ((w253013 I).symm (w590466 _ b))
  refine Fintype.expect_equiv σ _ _ fun a => ?_
  simp only [Finset.dens]
  congr 4
  refine congrArg (Nat.cast (R := ℚ≥0)) (Finset.card_equiv σ fun b => ?_)
  simpa using key a b

theorem w668617 {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have E : ∀ a, {b // f b = a} ≃ {b // f' b = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h a)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv f')), fun b => ?_⟩
  exact (E (f b) ⟨b, rfl⟩).2

end w357961.w225091

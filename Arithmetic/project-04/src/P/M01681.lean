module

public import P.M73749
import P.M99147
import P.M12953

@[expose] public section

noncomputable section
namespace w357961.w946979

theorem w596407 (I : Finset v642603) : ∃ (I' : Finset v642603) (g : w354531 v642603), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (w253013 I).move g.1 = w253013 I' ∧ (v187697 I).move g.1 = v187697 I' := by
  obtain ⟨σ, size, -, w215328, fix⟩ := v970255 I ∅
  obtain ⟨g, hg, -, move⟩ := w820164 σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, w215328.symm.mono_left Finset.subset_union_right, hg, move I⟩

variable {N : Type} [w855532 N] [DecidableEq N] {I : Finset N}

private theorem w744597 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (p : v257026 N → Prop) :
    w932335.v780494 (fun a => p (g (v973109 I a))) = w932335.v780494 fun a => p (v973109 I a) := by
  classical
  let e : ((n : I) → Fin (w855532.size (n : N))) → (n : I) → Fin (w855532.size (n : N)) :=
    fun a n => g (v973109 I a) n
  have comm : ∀ a, v973109 I (e a) = g (v973109 I a) := fun a => funext fun n => by
    by_cases hn : n ∈ I
    · simp [v973109, hn, e]
    · rw [w359708.w741378.1 (hg.1 _) n hn]
      simp [v973109, hn]
  have inj : Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [v973109] using this
  unfold w932335.v780494
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]

private theorem w329214 {α β : Type} (f : v257026 N → α) (f' : v257026 N → β)
    (h : w536605 I (Setoid.ker f ⊓ Setoid.ker f') = w536605 I (Setoid.ker f) + w536605 I (Setoid.ker f')) (a : α) (b : β) :
    w932335.v780494 (fun c => (f (v973109 I c), f' (v973109 I c)) = (a, b)) =
      w932335.v780494 (fun c => f (v973109 I c) = a) * w932335.v780494 fun c => f' (v973109 I c) = b := by
  have ker : ∀ {γ : Type} (k : v257026 N → γ), w536605 I (Setoid.ker k) = w932335.H fun c => k (v973109 I c) := fun k =>
    (w035656 I _).trans (w932335.w684151 fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair : Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using w932335.w533461 h a b

theorem w307760 {Y Y' : v973332 N} (hY : Y.w662836 I) (hY' : Y'.w662836 I) {g : Equiv.Perm (v257026 N)}
    (hg : Renaming g I) (h : w536605 I (Y ⊓ Y') = w536605 I Y + w536605 I Y')
    (h' : w536605 I (Y ⊓ Y'.move g) = w536605 I Y + w536605 I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker : Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.w351074 hY').1
  obtain ⟨k, hk, e⟩ := w855205 I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := w329214 (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only [Setoid.ker_mk_eq] using h) a b
      have w997294 := w329214 (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show w932335.v780494 (fun c => Quotient.mk Y' (g.symm (v973109 I c)) = b) = _ from
        w744597 hg.v308409 fun ω => Quotient.mk Y' ω = b, ← law, w932335.v780494, w932335.v780494,
        div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at w997294
      unfold w515671
      convert w997294.symm
  have back : ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [w359708.w863001, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [w359708.w863001, w359708.w863001, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]

theorem w344678 {I : Finset v642603} {Y Y' : v973332 v642603} (hY : Y.w662836 I) (hY' : Y'.w662836 I)
    (h : w536605 I (Y ⊓ Y') = w536605 I Y + w536605 I Y') :
    ∃ (k : w354531 v642603) (I' : Finset v642603), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).w662836 I' := by
  obtain ⟨I', g, hd, hg, w746456, -⟩ := w596407 I
  have left : I ⊆ I ∪ I' := Finset.subset_union_left
  have on : (Y'.move g.1).w662836 I' := w746456.ge.trans ((v973332.w529775 _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := w307760 ((w359708.w581793 left).trans hY)
    ((w359708.w581793 left).trans hY') hg
    (by rw [w777642 left (le_inf hY hY'), w777642 left hY, w777642 left hY', h])
    (by rw [w054016 hd hY on, w777642 left hY, w777642 Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩

end w357961.w946979

module
public import P.M73749
import P.M99147
import P.M12953

@[expose] public section

noncomputable section
namespace w357961.w946979

theorem w596407 (I : Finset v642603) : ∃ (I' : Finset v642603) (g : w354531 v642603), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (w253013 I).move g.1 = w253013 I' ∧ (v187697 I).move g.1 = v187697 I' := by
  obtain ⟨σ, hσ, -, hd, hfix⟩ := v970255 I I
  obtain ⟨g, hg, -, hm⟩ := w820164 σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  exact ⟨_, ⟨g, _, hg⟩, (hd.mono_right Finset.subset_union_left).symm, hg, hm I⟩

variable {N : Type} [w855532 N] [DecidableEq N] {I : Finset N}

private theorem w744597 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (p : v257026 N → Prop) :
    w932335.v780494 (fun a => p (g (v973109 I a))) = w932335.v780494 fun a => p (v973109 I a) := by
  classical
  have key : ∀ a, g (v973109 I a) = v973109 I fun n => g (v973109 I a) n := fun a => by
    funext n
    by_cases hn : n ∈ I
    · simp [v973109, hn]
    · rw [w359708.w741378.1 (hg.1 _) n hn]; simp [v973109, hn]
  have inj : Function.Injective fun a (n : I) => g (v973109 I a) n := fun a b e => by
    have e' := g.injective ((key a).trans ((congrArg (v973109 I) e).trans (key b).symm))
    funext n; simpa [v973109, n.2] using congrFun e' n
  set e := Equiv.ofBijective _ inj.bijective_of_finite
  simp only [show ∀ a, g (v973109 I a) = v973109 I (e a) from key, w932335.v780494]
  congr 2
  exact Finset.card_equiv e (by simp)

private theorem w329214 {α β : Type} (f : v257026 N → α) (f' : v257026 N → β)
    (h : w536605 I (Setoid.ker f ⊓ Setoid.ker f') = w536605 I (Setoid.ker f) + w536605 I (Setoid.ker f')) (a : α) (b : β) :
    w932335.v780494 (fun c => (f (v973109 I c), f' (v973109 I c)) = (a, b)) =
      w932335.v780494 (fun c => f (v973109 I c) = a) * w932335.v780494 fun c => f' (v973109 I c) = b := by
  have hH : ∀ {γ : Type} (u : v257026 N → γ), w536605 I (Setoid.ker u) = w932335.H fun c => u (v973109 I c) :=
    fun u => (w035656 I _).trans (w932335.w684151 fun x y =>
      (Quotient.eq (r := Setoid.ker u)).symm)
  have hp := hH fun c => (f c, f' c)
  rw [show Setoid.ker (fun c => (f c, f' c)) = Setoid.ker f ⊓ Setoid.ker f' from
    Setoid.ext fun _ _ => Prod.ext_iff] at hp
  simpa only [Prod.mk.injEq] using w932335.w533461 (by rw [← hp, ← hH, ← hH, h]) a b

theorem w307760 {Y Y' : v973332 N} (hY : Y.w662836 I) (hY' : Y'.w662836 I) {g : Equiv.Perm (v257026 N)}
    (hg : Renaming g I) (h : w536605 I (Y ⊓ Y') = w536605 I Y + w536605 I Y')
    (h' : w536605 I (Y ⊓ Y'.move g) = w536605 I Y + w536605 I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  have mv : ∀ (S : v973332 N) (p : Equiv.Perm (v257026 N)),
      Setoid.ker (fun ω => Quotient.mk S (p.symm ω)) = S.move p := fun _ _ => Setoid.ext fun _ _ => Quotient.eq
  obtain ⟨k, hk, hf⟩ := w855205 I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun a b e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound ((hg.w351074 hY').1 e))) fun ⟨u, v⟩ => by
      have e1 := w329214 (Quotient.mk Y) (Quotient.mk Y') (by rwa [Setoid.ker_mk_eq, Setoid.ker_mk_eq]) u v
      have e2 := w329214 (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω)) (by rwa [Setoid.ker_mk_eq, mv]) u v
      have w694113 := w744597 (g := g.symm) hg.v308409 fun ω => Quotient.mk Y' ω = v
      beta_reduce at e1 e2 w694113
      rw [← w694113, ← e2] at e1
      unfold w932335.v780494 at e1
      exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 e1
  have e := fun a => Prod.ext_iff.1 (hf (k.symm a))
  simp only [Equiv.apply_symm_apply] at e
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← mv, ← funext fun a => (e a).1, Setoid.ker_mk_eq]
  · rw [← mv, ← mv, ← funext fun a => (e a).2]

theorem w344678 {I : Finset v642603} {Y Y' : v973332 v642603} (hY : Y.w662836 I) (hY' : Y'.w662836 I)
    (h : w536605 I (Y ⊓ Y') = w536605 I Y + w536605 I Y') :
    ∃ (k : w354531 v642603) (I' : Finset v642603), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).w662836 I' := by
  obtain ⟨I', g, hd, hg, hf, -⟩ := w596407 I
  have sub := Finset.subset_union_left (s₁ := I) (s₂ := I')
  have w513829 : ∀ {Z : v973332 v642603}, Z.w662836 I → Z.w662836 (I ∪ I') := fun w512847 => (w359708.w581793 sub).trans w512847
  have w332140 : (Y'.move g.1).w662836 I' := (hf ▸ (v973332.w529775 g.1).2 hY' : w253013 I' ≤ _)
  obtain ⟨k, hk, w917051, w778583⟩ := w307760 (w513829 hY) (w513829 hY') hg
    (by rw [w777642 sub (le_inf hY hY'), w777642 sub hY, w777642 sub hY', h])
    (by rw [w054016 hd hY w332140, w777642 sub hY,
      w777642 Finset.subset_union_right w332140])
  exact ⟨⟨k, _, hk⟩, I', hd, w917051, w778583 ▸ w332140⟩

end w357961.w946979

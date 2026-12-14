module
public import P.M85227
public import P.M12953

@[expose] public section

noncomputable section
namespace w357961.w253223
open w359708
set_option linter.unusedSectionVars false
variable {N : Type} [w855532 N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : v973332 N}

def w392675 (I : Finset N) (a b : v257026 N) : v257026 N := fun n => if n ∈ I then b n else a n

theorem w491721 (a b : v257026 N) : w253013 I (w392675 I a b) b := w947243.2 fun _ hn => ite_eq_left hn
theorem w611570 (a b : v257026 N) : v187697 I a (w392675 I a b) := w741378.2 fun _ hn => (ite_eq_right
    hn).symm

theorem w480862 {a b : v257026 N} (h : v187697 I a b) : w392675 I a b = b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [w392675, hn, w741378.1 h n]

theorem w229065 (c : v257026 N) {a b : v257026 N} (h : w253013 I a b) : w392675 I c a = w392675 I c b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [w392675, hn, w947243.1 h n]

theorem w600853 (c a : v257026 N) : w392675 I' c (w392675 I c a) = w392675 (I ∩ I') c a :=
  funext fun n => by by_cases h₁ : n ∈ I <;> by_cases h₂ : n ∈ I' <;> simp [w392675, h₁, h₂]

theorem w963656 (hd : Disjoint I I') : v187697 I ≤ w253013 I' :=
  fun _ _ e => w947243.2 fun n hn => w741378.1 e n (Finset.disjoint_right.1 hd hn)

theorem w918819 : w253013 I ⊓ v187697 I = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n =>
  if hn : n ∈ I then w947243.1 e.1 n hn else w741378.1 e.2 n hn

theorem w758129 (h : Y ≤ w253013 I) : Y ⊓ v187697 I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans w918819.le)

theorem w251443 (h : Y.w662836 I) (le : I ⊆ I') : Y.w662836 I' := (w581793 le).trans h

theorem w787083 (h : Y.w662836 I) (h' : Y'.w662836 I') : (Y ⊓ Y').w662836 (I ∪ I') :=
  le_inf (w251443 h Finset.subset_union_left) (w251443 h' Finset.subset_union_right)

theorem w133270 (h : Y.w662836 I) (h' : Y.w662836 I') : Y.w662836 (I ∩ I') := fun a b e =>
  Y.trans (h' (w947243.2 fun n hn => by by_cases hI : n ∈ I <;> simp [w392675, hI, hn, w947243.1 e
      n]))
    (h (w491721 a b))

theorem w373396 (h : Y.w662836 I) : Y ⊓ v187697 I ⊔ w253013 I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  exact (Y ⊓ v187697 I ⊔ w253013 I).trans
    (le_sup_left (a := Y ⊓ v187697 I) ⟨Y.trans e (Y.symm (h (w491721 a b))), w611570 a b⟩)
    (le_sup_right (b := w253013 I) (w491721 a b))

theorem w430595 (h : Y.w662836 I) (h' : Y'.w662836 I') (hd : Disjoint I I') :
    Y ⊓ v187697 I ⊔ Y' ⊓ v187697 I' = Y ⊓ Y' ⊓ v187697 (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left (inf_le_right.trans ((w963656
      hd).trans h')))
    (inf_le_right.trans (w244883 Finset.subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((w963656 hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (w244883 Finset.subset_union_right))))
    fun a b e => ?_
  obtain ⟨⟨w679729, eY'⟩, w430807⟩ := e
  have w093832 : w253013 I' (w392675 I a b) a := w947243.2 fun n hn => ite_eq_right (Finset.disjoint_right.1
      hd hn)
  have hcb : v187697 I' (w392675 I a b) b :=
    w741378.2 fun n hn => by by_cases hI : n ∈ I <;> simp [w392675, hI, hn, w741378.1 w430807 n]
  exact (Y ⊓ v187697 I ⊔ Y' ⊓ v187697 I').trans
    (le_sup_left (a := Y ⊓ v187697 I) ⟨Y.trans w679729 (Y.symm (h (w491721 a b))), w611570 a b⟩)
    (le_sup_right (b := Y' ⊓ v187697 I') ⟨Y'.trans (h' w093832) eY', hcb⟩)

def w773527 (I : Finset N) (Z : v973332 N) : Prop := ∀ c a b, Z a b → Z (w392675 I c a) (w392675 I c b)

theorem w190002 (h : Y.w662836 I) : w773527 I (Y ⊓ v187697 I) := fun c a b e =>
  ⟨Y.trans (h (w491721 c a)) (Y.trans e.1 (Y.symm (h (w491721 c b)))),
    w741378.2 fun _ hn => (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem w773527.v003453 (h : w773527 I Z) (h' : w773527 I' Z) : w773527 (I ∩ I') Z := fun c a b e => by
  rw [← w600853, ← w600853]
  exact h' c _ _ (h c a b e)

theorem w773527.w479554 (h : w773527 I Z) (le : Z ≤ v187697 I) : Z = (Z ⊔ w253013 I) ⊓ v187697 I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have := sup_le (a := Z) (b := w253013 I) (c := Setoid.comap (w392675 I a) Z) (fun x y e' => h a x y e')
    (fun x y e' => by change Z (w392675 I a x) (w392675 I a y); rw [w229065 a e']) e.1
  change Z (w392675 I a a) (w392675 I a b) at this
  rwa [w480862 ((v187697 I).refl' a), w480862 e.2] at this

theorem w220362 (h : Z ≤ v187697 I) (h' : Z ≤ v187697 I') : Z ≤ v187697 (I ∩ I') := fun _ _ e =>
  w741378.2 fun n hn => by
    rcases not_and_or.1 (Finset.mem_inter.not.1 hn) with hn | hn
    exacts [w741378.1 (h e) n hn, w741378.1 (h' e) n hn]

theorem w390046 (g : Equiv.Perm (v257026 N)) : (⊥ : v973332 N).move g = ⊥ := (w627128 g).map_bot
theorem w977452 (g : Equiv.Perm (v257026 N)) : (⊤ : v973332 N).move g = ⊤ := (w627128 g).map_top

private theorem w567543 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : v257026 N} (e : v187697 I' x y) : v187697 I' (g x) (g y) := w741378.2 fun n hn => by
  by_cases hI : n ∈ I
  · exact w947243.1 (hg.2 x y (w947243.2 fun m hm => w741378.1 e m (Finset.disjoint_left.1 hd
      hm))) n hI
  · rw [w741378.1 (hg.1 x) n hI, w741378.1 (hg.1 y) n hI]
    exact w741378.1 e n hn

theorem w564245 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (v187697 I').move g = v187697 I' :=
  Setoid.ext fun a b => ⟨fun e => by simpa only [Equiv.apply_symm_apply] using w567543 hg hd e,
    fun e => w567543 hg.v308409 hd e⟩

theorem w959297 {g r : Equiv.Perm (v257026 N)} (hg : Renaming g I) (h₁ : (w253013 I).move r = w253013
    I')
    (h₂ : (v187697 I).move r = v187697 I') : Renaming (r * g * r⁻¹) I' := by
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · rw [← h₂]; change v187697 I (r.symm (r _)) _; rw [Equiv.symm_apply_apply]; exact hg.1 _
  · rw [← h₁] at e ⊢; change w253013 I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hg.2 _ _ e

end w357961.w253223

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
theorem w611570 (a b : v257026 N) : v187697 I a (w392675 I a b) := w741378.2 fun _ hn => (ite_eq_right hn).symm

theorem w480862 {a b : v257026 N} (h : v187697 I a b) : w392675 I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (w741378.1 h n hn)]

theorem w229065 (c : v257026 N) {a b : v257026 N} (h : w253013 I a b) : w392675 I c a = w392675 I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [w392675, hn, ite_true, w947243.1 h n hn]
  · simp only [w392675, hn, ite_false]

theorem w600853 (c a : v257026 N) : w392675 I' c (w392675 I c a) = w392675 (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [w392675, hn, hn']

theorem w963656 (hd : Disjoint I I') : v187697 I ≤ w253013 I' :=
  fun _ _ e => w947243.2 fun n hn => w741378.1 e n (Finset.disjoint_right.1 hd hn)

theorem w918819 : w253013 I ⊓ v187697 I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [w947243.1 e.1 n hn, w741378.1 e.2 n hn]

theorem w758129 (h : Y ≤ w253013 I) : Y ⊓ v187697 I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans w918819.le)

theorem w251443 (h : Y.w662836 I) (le : I ⊆ I') : Y.w662836 I' := (w581793 le).trans h

theorem w787083 (h : Y.w662836 I) (h' : Y'.w662836 I') : (Y ⊓ Y').w662836 (I ∪ I') :=
  le_inf (w251443 h Finset.subset_union_left) (w251443 h' Finset.subset_union_right)

theorem w133270 (h : Y.w662836 I) (h' : Y.w662836 I') : Y.w662836 (I ∩ I') := fun a b e =>
  Y.trans (h' (w947243.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [w392675, ite_eq_left hI, w947243.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [w392675, ite_eq_right hI])) (h (w491721 a b))

theorem w373396 (h : Y.w662836 I) : Y ⊓ v187697 I ⊔ w253013 I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ v187697 I) a (w392675 I a b) := ⟨Y.trans e (Y.symm (h (w491721 a b))), w611570 a b⟩
  exact (Y ⊓ v187697 I ⊔ w253013 I).trans (le_sup_left (a := Y ⊓ v187697 I) h₁) (le_sup_right (b := w253013 I) (w491721 a b))

theorem w430595 (h : Y.w662836 I) (h' : Y'.w662836 I') (hd : Disjoint I I') :
    Y ⊓ v187697 I ⊔ Y' ⊓ v187697 I' = Y ⊓ Y' ⊓ v187697 (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((w963656 hd).trans h')
  · exact inf_le_right.trans (w244883 Finset.subset_union_left)
  · exact inf_le_right.trans ((w963656 hd.symm).trans h)
  · exact inf_le_right.trans (w244883 Finset.subset_union_right)
  have h₁ : (Y ⊓ v187697 I) a (w392675 I a b) := ⟨Y.trans e.1.1 (Y.symm (h (w491721 a b))), w611570 a b⟩
  have h₂ : (Y' ⊓ v187697 I') (w392675 I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (w963656 hd (w611570 a b)))) e.1.2, w741378.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (w741378.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ v187697 I') h₁) (le_sup_right (a := Y ⊓ v187697 I) h₂)

def w773527 (I : Finset N) (Z : v973332 N) : Prop := ∀ c a b, Z a b → Z (w392675 I c a) (w392675 I c b)

theorem w190002 (h : Y.w662836 I) : w773527 I (Y ⊓ v187697 I) := fun c a b e =>
  ⟨Y.trans (h (w491721 c a)) (Y.trans e.1 (Y.symm (h (w491721 c b)))),
    (v187697 I).trans ((v187697 I).symm (w611570 c a)) (w611570 c b)⟩

theorem w773527.v003453 (h : w773527 I Z) (h' : w773527 I' Z) : w773527 (I ∩ I') Z := fun c a b e => by
  simpa only [w600853] using h' c _ _ (h c a b e)

theorem w773527.w479554 (h : w773527 I Z) (le : Z ≤ v187697 I) : Z = (Z ⊔ w253013 I) ⊓ v187697 I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ w253013 I ≤ Setoid.comap (w392675 I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (w392675 I a u) (w392675 I a v)
      rw [w229065 a huv]
  have := hle e.1
  change Z (w392675 I a a) (w392675 I a b) at this
  rwa [w480862 ((v187697 I).refl' a), w480862 e.2] at this

theorem w220362 (h : Z ≤ v187697 I) (h' : Z ≤ v187697 I') : Z ≤ v187697 (I ∩ I') := fun a b e =>
  w741378.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [w741378.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), w741378.1 (h e) n hI]

theorem w390046 (g : Equiv.Perm (v257026 N)) : (⊥ : v973332 N).move g = ⊥ := (w627128 g).map_bot
theorem w977452 (g : Equiv.Perm (v257026 N)) : (⊤ : v973332 N).move g = ⊤ := (w627128 g).map_top

theorem w564245 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (v187697 I').move g = v187697 I' := by
  have split : v187697 I' = w253013 I ⊓ v187697 (I ∪ I') := by
    refine le_antisymm (le_inf (w963656 hd.symm) (w244883 Finset.subset_union_right)) fun a b e => ?_
    refine w741378.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [w947243.1 e.1 n hI, w741378.1 e.2 n (by simp [hI, hn])]
  rw [split, v973332.w005936, hg.w901088.1, (hg.mono Finset.subset_union_left).w901088.2]

theorem w959297 {g r : Equiv.Perm (v257026 N)} (hg : Renaming g I) (h₁ : (w253013 I).move r = w253013 I')
    (h₂ : (v187697 I).move r = v187697 I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [w863001, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [w863001, Equiv.Perm.inv_def] using hg.2 _ _ (w863001.1 e)

end w357961.w253223

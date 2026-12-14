module

public import P.M73749
public import P.M12953

@[expose] public section

noncomputable section
namespace w357961.w889567
open w359708 w142571
set_option linter.unusedSectionVars false
variable {N : Type} [w855532 N] [DecidableEq N] {I I' D : Finset N} {x x' : w142571 N} {Y Y' Z : v973332 N}

private def w392675 (I : Finset N) (a b : v257026 N) : v257026 N := fun n => if n ∈ I then b n else a n

private theorem w491721 (a b : v257026 N) : w253013 I (w392675 I a b) b := w947243.2 fun _ hn => ite_eq_left hn
private theorem w611570 (a b : v257026 N) : v187697 I a (w392675 I a b) := w741378.2 fun _ hn => (ite_eq_right hn).symm

theorem w963656 (hd : Disjoint I D) : v187697 I ≤ w253013 D :=
  fun _ _ e => w947243.2 fun n hn => w741378.1 e n (Finset.disjoint_right.1 hd hn)

theorem w918819 : w253013 I ⊓ v187697 I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [w947243.1 e.1 n hn, w741378.1 e.2 n hn]

theorem w373396 (h : Y.w662836 I) : Y ⊓ v187697 I ⊔ w253013 I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ v187697 I) a (w392675 I a b) := ⟨Y.trans e (Y.symm (h (w491721 a b))), w611570 a b⟩
  exact (Y ⊓ v187697 I ⊔ w253013 I).trans (le_sup_left (a := Y ⊓ v187697 I) h₁) (le_sup_right (b := w253013 I) (w491721 a b))

theorem w781621 (hY : Y.w662836 I) (w512847 : Z.w662836 I) (hd : Disjoint I D) (h : Y ⊓ w253013 D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (w491721 a b))), w963656 hd (w611570 a b)⟩) (w512847 (w491721 a b))

theorem w245513 (x : w142571 N) (I : Finset N) (t : ℝ) : (x.v377247 I t).w662836 I := le_sup_right

theorem w196757 (h : x.w892331 I) : Monotone (x.v377247 I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem w845438 (h : x.w892331 I) {t : ℝ} (ht : 0 < t) : x.v377247 I t = x t := sup_eq_left.2 (h.pos t ht)

theorem w570245 (ϱ t : ℝ) : (x.lift ϱ I).v377247 I t = x.v377247 I (t - ϱ) := by
  rw [w142571.v377247, w142571.lift]
  split_ifs
  exacts [w373396 (w245513 x I _), sup_eq_left.2 (w245513 x I _)]

theorem w402580 (h : Y.w662836 I) (t : ℝ) : (F Y).v377247 I t = if t ≤ 0 then w253013 I else if t ≤ 1 then Y else ⊤ := by
  rw [w142571.v377247, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem w168728 (t : ℝ) : (v665726 : w142571 N).v377247 I t = if t ≤ 0 then w253013 I else ⊤ := by
  rw [v665726, w402580 le_top, ite_self]

theorem w835970 (t : ℝ) : (F (w253013 I)).v377247 I t = if t ≤ 1 then w253013 I else ⊤ := by
  rw [w402580 le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem w008293 (t : ℝ) : (w747705 ⊤ I).v377247 I t = if t ≤ -1 then w253013 I else ⊤ := by
  rw [w142571.v377247, w747705]
  split_ifs
  exacts [bot_sup_eq _, w373396 le_top, top_sup_eq _]

theorem w651878 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).v377247 I t = (x.v377247 I t).move g := by
  rw [w142571.v377247, w142571.v377247, v973332.w651894, hg.w901088.1]
  rfl

theorem w187147 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').v377247 (I ∪ I') t = x.v377247 I t ⊓ x'.v377247 I' t := by
  have le : w253013 (I ∪ I') ≤ x.v377247 I t ⊓ x'.v377247 I' t :=
    le_inf ((w581793 Finset.subset_union_left).trans (w245513 x I t))
      ((w581793 Finset.subset_union_right).trans (w245513 x' I' t))
  rw [w142571.v377247, w142571.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((w963656 hd).trans (w245513 x' I' t))
    · exact inf_le_right.trans ((w963656 hd.symm).trans (w245513 x I t))
    ·
      have h₁ : (x.v377247 I t ⊓ v187697 I) a (w392675 I a b) :=
        ⟨(x.v377247 I t).trans e.1 ((x.v377247 I t).symm (w245513 x I t (w491721 a b))), w611570 a b⟩
      have h₂ : (x'.v377247 I' t ⊓ v187697 I') (w392675 I a b) (w392675 I' (w392675 I a b) b) :=
        ⟨(x'.v377247 I' t).trans ((x'.v377247 I' t).symm (w245513 x' I' t (w963656 hd (w611570 a b))))
          ((x'.v377247 I' t).trans e.2 ((x'.v377247 I' t).symm (w245513 x' I' t (w491721 _ b)))), w611570 _ b⟩
      have h₃ : w253013 (I ∪ I') (w392675 I' (w392675 I a b) b) b := w947243.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [w392675, hn]
      exact Setoid.trans' _ (le_sup_left (b := w253013 (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.v377247 I' t ⊓ v187697 I') h₁) (le_sup_right (a := x.v377247 I t ⊓ v187697 I) h₂)))
        (le_sup_right (b := w253013 (I ∪ I')) h₃)
  · rw [← w845438 h (not_le.1 ht), ← w845438 h' (not_le.1 ht), sup_eq_left.2 le]

theorem w989899 (h : x.w892331 I) (hd : Disjoint I D) (t : ℝ) :
    x.v377247 (I ∪ D) t = x.v377247 I t ⊓ (v665726 : w142571 N).v377247 D t := by
  rw [← w187147 h w142571.w413883 hd, w020905]

theorem w546084 (hY : Y.w662836 I) (p : Prop) [Decidable p] :
    Y ≤ (if p then w253013 I else ⊤) ∨ (if p then w253013 I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end w357961.w889567

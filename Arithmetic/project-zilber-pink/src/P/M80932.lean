module
public import P.M73749
public import P.M12953

@[expose] public section

noncomputable section
namespace w357961.w889567
open w359708 w142571
variable {N : Type} [w855532 N] [DecidableEq N] {I I' D : Finset N} {x x' : w142571 N} {Y Y' Z : v973332 N}

private def w392675 (I : Finset N) (a b : v257026 N) : v257026 N := fun n => if n ∈ I then b n else a n
private theorem w491721 (a b : v257026 N) : w253013 I (w392675 I a b) b := w947243.2 fun n hn => by simp [w392675, hn]
private theorem w611570 (a b : v257026 N) : v187697 I a (w392675 I a b) := w741378.2 fun n hn => by simp [w392675, hn]
private theorem w550118 (h : Y.w662836 I) {a b : v257026 N} (e : w253013 I a b) : Y a b := h e
private theorem w304459 {r s : v973332 N} {a c b : v257026 N} (h₁ : r a c) (h₂ : s c b) : (r ⊔ s) a b :=
  Setoid.trans' _ (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem w963656 (hd : Disjoint I D) : v187697 I ≤ w253013 D :=
  fun _ _ e => w947243.2 fun n hn => w741378.1 e n (Finset.disjoint_right.1 hd hn)

theorem w918819 : w253013 I ⊓ v187697 I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [w947243.1 e.1 n hn, w741378.1 e.2 n hn]

theorem w373396 (h : Y.w662836 I) : Y ⊓ v187697 I ⊔ w253013 I = Y :=
  le_antisymm (sup_le inf_le_left h) fun a b e =>
    w304459 ⟨Setoid.trans' Y e (Setoid.symm' Y (w550118 h (w491721 a b))),
        w611570 a b⟩ (w491721 a b)

theorem w781621 (hY : Y.w662836 I) (w512847 : Z.w662836 I) (hd : Disjoint I D) (h : Y ⊓ w253013 D ≤ Z) : Y ≤ Z := fun a b e => by
  have hc : (Y ⊓ w253013 D) a (w392675 I a b) :=
    ⟨Setoid.trans' Y e (Setoid.symm' Y (w550118 hY (w491721 a b))), w963656 hd (w611570 a b)⟩
  exact Setoid.trans' Z (h hc) (w550118 w512847 (w491721 a b))

theorem w245513 (x : w142571 N) (I : Finset N) (t : ℝ) : (x.v377247 I t).w662836 I := le_sup_right

theorem w196757 (h : x.w892331 I) : Monotone (x.v377247 I) := fun _ _ hst => sup_le_sup_right (h.mono hst) _

theorem w845438 (h : x.w892331 I) {t : ℝ} (ht : 0 < t) : x.v377247 I t = x t := sup_eq_left.2 (h.pos t ht)

theorem w570245 (ϱ t : ℝ) : (x.lift ϱ I).v377247 I t = x.v377247 I (t - ϱ) := by
  simp only [w142571.v377247, w142571.lift]
  split_ifs
  · exact w373396 (w245513 x I _)
  · exact sup_eq_left.2 (w245513 x I _)

theorem w402580 (h : Y.w662836 I) (t : ℝ) : (F Y).v377247 I t = if t ≤ 0 then w253013 I else if t ≤ 1 then Y else ⊤ := by
  simp only [w142571.v377247, w142571.F]
  split_ifs
  · simp
  · exact sup_eq_left.2 h
  · simp

theorem w168728 (t : ℝ) : (v665726 : w142571 N).v377247 I t = if t ≤ 0 then w253013 I else ⊤ := by
  simp only [w142571.v377247, w142571.v665726, w142571.F]
  split_ifs <;> first | linarith | simp

theorem w835970 (t : ℝ) : (F (w253013 I)).v377247 I t = if t ≤ 1 then w253013 I else ⊤ := by
  simp only [w142571.v377247, w142571.F]
  split_ifs <;> first | linarith | simp

theorem w008293 (t : ℝ) : (w747705 ⊤ I).v377247 I t = if t ≤ -1 then w253013 I else ⊤ := by
  simp only [w142571.v377247, w142571.w747705]
  split_ifs
  · simp
  · exact w373396 le_top
  · simp

theorem w651878 {g : Equiv.Perm (v257026 N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).v377247 I t = (x.v377247 I t).move g := by
  simp only [w142571.v377247, w142571.move]
  rw [v973332.w651894, hg.w901088.1]

theorem w187147 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').v377247 (I ∪ I') t = x.v377247 I t ⊓ x'.v377247 I' t := by
  simp only [w142571.v377247, w142571.add]
  split_ifs with ht
  · apply le_antisymm
    · have hx : x t ≤ v187697 I := (h.neg t ht).le.trans inf_le_right
      have hx' : x' t ≤ v187697 I' := (h'.neg t ht).le.trans inf_le_right
      refine sup_le (sup_le (le_inf le_sup_left ?_) (le_inf ?_ le_sup_left)) (le_inf ?_ ?_)
      · exact hx.trans ((w963656 hd).trans le_sup_right)
      · exact hx'.trans ((w963656 hd.symm).trans le_sup_right)
      · exact (w581793 Finset.subset_union_left).trans le_sup_right
      · exact (w581793 Finset.subset_union_right).trans le_sup_right
    · intro a b e
      have hac : x t a (w392675 I a b) := by
        rw [h.neg t ht]
        exact ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (w550118 (w245513 x I t) (w491721 a b))),
            w611570 a b⟩
      have hcd : x' t (w392675 I a b) (w392675 I' (w392675 I a b) b) := by
        rw [h'.neg t ht]
        refine ⟨?_, w611570 _ b⟩
        have hca := Setoid.symm' _ (w550118 (w245513 x' I' t) (w963656 hd (w611570 a b)))
        exact Setoid.trans' _ hca (Setoid.trans' _ e.2
          (Setoid.symm' _ (w550118 (w245513 x' I' t) (w491721 _ b))))
      refine w304459 (w304459 hac hcd) (w947243.2 fun n hn => ?_)
      by_cases h1 : n ∈ I'
      · simp [w392675, h1]
      · simp [w392675, h1, (Finset.mem_union.1 hn).resolve_right h1]
  · have ht' : 0 < t := not_le.1 ht
    rw [sup_eq_left.2 (h.pos t ht'), sup_eq_left.2 (h'.pos t ht')]
    exact sup_eq_left.2 (le_inf ((w581793 Finset.subset_union_left).trans (h.pos t ht'))
      ((w581793 Finset.subset_union_right).trans (h'.pos t ht')))

theorem w989899 (h : x.w892331 I) (hd : Disjoint I D) (t : ℝ) :
    x.v377247 (I ∪ D) t = x.v377247 I t ⊓ (v665726 : w142571 N).v377247 D t := by
  have := w187147 h (w357961.w142571.w413883 (I := D)) hd t
  rwa [w357961.w142571.w020905] at this

theorem w546084 (hY : Y.w662836 I) (p : Prop) [Decidable p] :
    Y ≤ (if p then w253013 I else ⊤) ∨ (if p then w253013 I else ⊤) ≤ Y := by
  split_ifs
  exacts [Or.inr hY, Or.inl le_top]

end w357961.w889567

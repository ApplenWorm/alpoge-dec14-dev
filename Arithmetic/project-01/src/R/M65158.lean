import Mathlib
import R.M91027
import R.M37445
import R.M20838

namespace w947660

namespace w067216

private theorem w330866 {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq β] (f : α → β) (hf : StrictMono f) (s : Finset α) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  have hlt' : List.Pairwise (· < ·) ((s.image f).sort (· ≤ ·)) :=
    (Finset.sortedLT_sort (s.image f)).pairwise
  have w428092 : List.Pairwise (· < ·) ((s.sort (· ≤ ·)).map f) :=
    (Finset.sortedLT_sort s).pairwise.map f (fun _ _ hab => hf hab)
  refine List.Pairwise.eq_of_mem_iff hlt' w428092 ?_
  intro b
  simp [Finset.mem_sort]

theorem w422099 {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J : Finset (Fin n)) :
    w797292 (J.image φ) = (J.sort (· ≤ ·)).map (fun j => ((φ j : Fin n') : ℕ)) := by
  rw [w702990, w330866 φ hφ J, List.map_map]
  rfl

theorem w207137 {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) (l l' : List α) :
    List.Lex (· < ·) (l.map f) (l'.map f) ↔ List.Lex (· < ·) l l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil =>
      simp only [List.map_nil]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_true List.Lex.nil List.Lex.nil
  | cons a s ih =>
    cases l' with
    | nil =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_cons, List.cons_lex_cons_iff]
      constructor
      · rintro (h | ⟨h, h2⟩)
        · exact Or.inl (hf.lt_iff_lt.mp h)
        · exact Or.inr ⟨hf.injective h, (ih t).mp h2⟩
      · rintro (h | ⟨rfl, h2⟩)
        · exact Or.inl (hf h)
        · exact Or.inr ⟨rfl, (ih t).mpr h2⟩

theorem w531282 {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J J' : Finset (Fin n)) :
    List.Lex (· < ·) (w797292 (J.image φ)) (w797292 (J'.image φ)) ↔
      List.Lex (· < ·) (w797292 J) (w797292 J') := by
  have hg : StrictMono (fun j : Fin n => ((φ j : Fin n') : ℕ)) :=
    fun a b h => Fin.val_strictMono (hφ h)
  have h1 := w207137 _ hg (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have h2 := w207137 (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  rw [w422099 φ hφ J, w422099 φ hφ J',
    w702990, w702990]
  exact h1.trans h2.symm

theorem w550387 : w612578 :=
  fun _ _ f hf J J' _ => (w531282 f hf J J').symm

theorem w086121 {α : Type*} [LinearOrder α] [DecidableEq α] (s t : Finset α) :
    (∃ a ∈ s, a ∉ t ∧ ∀ b ∈ t, b ∉ s → a < b) ↔
      (∃ a ∈ s, a ∉ t ∧ ∀ b, b < a → (b ∈ s ↔ b ∈ t)) := by
  constructor
  · rintro ⟨a, w994966, hat, w159613⟩
    have w200276 : a ∈ (s \ t) ∪ (t \ s) :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨w994966, hat⟩)
    have w713276 : ((s \ t) ∪ (t \ s)).Nonempty := ⟨a, w200276⟩
    have w395796 : ((s \ t) ∪ (t \ s)).min' w713276 ∈ (s \ t) ∪ (t \ s) :=
      Finset.min'_mem _ w713276
    have w036682 : ((s \ t) ∪ (t \ s)).min' w713276 ∈ s ∧ ((s \ t) ∪ (t \ s)).min' w713276 ∉ t := by
      rcases Finset.mem_union.mp w395796 with h | h
      · exact ⟨(Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
        exact absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) a w200276)
          (not_le.mpr (w159613 _ h1 h2))
    refine ⟨((s \ t) ∪ (t \ s)).min' w713276, w036682.1, w036682.2, ?_⟩
    intro b hb
    have w619306 : b ∉ (s \ t) ∪ (t \ s) := fun h =>
      absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) b h) (not_le.mpr hb)
    constructor
    · intro h
      by_contra h'
      exact w619306 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
    · intro h
      by_contra h'
      exact w619306 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
  · rintro ⟨a, w994966, hat, w159613⟩
    refine ⟨a, w994966, hat, ?_⟩
    intro b hbt hbs
    rcases lt_trichotomy a b with h | rfl | h
    · exact h
    · exact absurd hbt hat
    · exact absurd ((w159613 b h).mpr hbt) hbs

def w469735 (n : ℕ) (j : Fin n) : ℕ := n - 1 - (j : ℕ)

theorem w793547 {n : ℕ} (j j' : Fin n) :
    w469735 n j < w469735 n j' ↔ j' < j := by
  have hj := j.isLt
  have hj' := j'.isLt
  simp only [w469735, Fin.lt_def]
  omega

theorem w624394 {n : ℕ} : Function.Injective (w469735 n) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have h' : n - 1 - (a : ℕ) = n - 1 - (b : ℕ) := h
  exact Fin.val_injective (by omega)

theorem w697067 {n : ℕ} (J : Finset (Fin n)) :
    _root_.w947660.w836307 J = ∑ e ∈ J.image (w469735 n), 2 ^ e := by
  have hinj : ∀ a ∈ J, ∀ b ∈ J, w469735 n a = w469735 n b → a = b :=
    fun a _ b _ h => w624394 h
  rw [Finset.sum_image hinj]
  rfl

theorem w556786 {n : ℕ} (J J' : Finset (Fin n)) :
    _root_.w947660.w836307 J' < _root_.w947660.w836307 J ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
  simp only [w697067]
  rw [(Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (le_refl 2)).trans
    Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  constructor
  · rintro ⟨e, he, w681963, hmax⟩
    obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.mp he
    refine ⟨a, haJ, ?_, ?_⟩
    · intro w639434
      exact w681963 (Finset.mem_image_of_mem _ w639434)
    · intro b hb w841186
      have hb1 : w469735 n b ∈ J'.image (w469735 n) := Finset.mem_image_of_mem _ hb
      have hb2 : w469735 n b ∉ J.image (w469735 n) := by
        intro hmem
        obtain ⟨c, hc, w215363⟩ := Finset.mem_image.mp hmem
        have hcb : c = b := w624394 w215363
        rw [hcb] at hc
        exact w841186 hc
      exact (w793547 b a).mp (hmax _ hb1 hb2)
  · rintro ⟨a, haJ, w639434, w159613⟩
    refine ⟨w469735 n a, Finset.mem_image_of_mem _ haJ, ?_, ?_⟩
    · intro hmem
      obtain ⟨c, hc, w215363⟩ := Finset.mem_image.mp hmem
      have hca : c = a := w624394 w215363
      rw [hca] at hc
      exact w639434 hc
    · rintro f hf w645174
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
      have w841186 : b ∉ J := by
        intro w841186
        exact w645174 (Finset.mem_image_of_mem _ w841186)
      exact (w793547 b a).mpr (w159613 b hb w841186)

private theorem w210254 {α : Type*} [LinearOrder α] :
    ∀ (L L' : List α), L.length = L'.length → List.Pairwise (· < ·) L →
      List.Pairwise (· < ·) L' →
      (List.Lex (· < ·) L L' ↔ ∃ a ∈ L, a ∉ L' ∧ ∀ b ∈ L', b ∉ L → a < b) := by
  intro L
  induction L with
  | nil =>
    intro L' hlen _ _
    cases L' with
    | nil =>
      constructor
      · intro h
        cases h
      · rintro ⟨a, ha, -⟩
        simp at ha
    | cons b t => simp at hlen
  | cons a s ih =>
    intro L' hlen hs hL'
    cases L' with
    | nil => simp at hlen
    | cons b t =>
      rw [List.pairwise_cons] at hs hL'
      have hlen' : s.length = t.length := by simpa using hlen
      rw [List.cons_lex_cons_iff]
      rcases lt_trichotomy a b with hab | hab | hab
      · constructor
        · intro _
          refine ⟨a, by simp, ?_, ?_⟩
          · intro hmem
            rcases List.mem_cons.mp hmem with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl b)
            · exact absurd (hL'.1 a h) (not_lt.mpr hab.le)
          · intro y hy _
            rcases List.mem_cons.mp hy with h | h
            · rw [h]
              exact hab
            · exact lt_trans hab (hL'.1 y h)
        · intro _
          exact Or.inl hab
      · subst hab
        have w647497 := ih t hlen' hs.2 hL'.2
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact absurd h (lt_irrefl _)
          · obtain ⟨x, hxs, hxt, w159613⟩ := w647497.mp h
            refine ⟨x, List.mem_cons.mpr (Or.inr hxs), ?_, ?_⟩
            · intro hx
              rcases List.mem_cons.mp hx with heq | hx
              · rw [heq] at hxs
                exact absurd (hs.1 _ hxs) (lt_irrefl _)
              · exact hxt hx
            · intro y hy w286368
              rcases List.mem_cons.mp hy with heq | hy
              · refine absurd ?_ w286368
                rw [heq]
                simp
              · exact w159613 y hy (fun w336925 => w286368 (List.mem_cons.mpr (Or.inr w336925)))
        · rintro ⟨x, hx, hxn, w159613⟩
          refine Or.inr ⟨rfl, w647497.mpr ?_⟩
          have hxs : x ∈ s := by
            rcases List.mem_cons.mp hx with h | h
            · refine absurd ?_ hxn
              rw [h]
              simp
            · exact h
          refine ⟨x, hxs, ?_, ?_⟩
          · intro hxt
            exact hxn (List.mem_cons.mpr (Or.inr hxt))
          · intro y hy w336925
            refine w159613 y (List.mem_cons.mpr (Or.inr hy)) ?_
            intro hy'
            rcases List.mem_cons.mp hy' with h | h
            · rw [h] at hy
              exact absurd (hL'.1 _ hy) (lt_irrefl _)
            · exact w336925 h
      · constructor
        · rintro (h | ⟨h, -⟩)
          · exact absurd h (not_lt.mpr hab.le)
          · rw [h] at hab
            exact absurd hab (lt_irrefl b)
        · rintro ⟨x, hx, hxn, w159613⟩
          have hbs : b ∉ a :: s := by
            intro hb
            rcases List.mem_cons.mp hb with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl a)
            · exact absurd (hs.1 b h) (not_lt.mpr hab.le)
          have hxb : x < b := w159613 b (by simp) hbs
          have hax : a ≤ x := by
            rcases List.mem_cons.mp hx with h | h
            · exact le_of_eq h.symm
            · exact le_of_lt (hs.1 x h)
          exact absurd hxb (not_lt.mpr (le_trans hab.le hax))

theorem w649483 {n : ℕ} (J J' : Finset (Fin n)) (hcard : J.card = J'.card) :
    _root_.w947660.w836307 J' < _root_.w947660.w836307 J ↔
      List.Lex (· < ·) (w797292 J) (w797292 J') := by
  have hlen : (J.sort (· ≤ ·)).length = (J'.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.length_sort, hcard]
  have w340300 : List.Pairwise (· < ·) (J.sort (· ≤ ·)) := (Finset.sortedLT_sort J).pairwise
  have w897694 : List.Pairwise (· < ·) (J'.sort (· ≤ ·)) := (Finset.sortedLT_sort J').pairwise
  have w428092 := w207137 (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have hA := w210254 (J.sort (· ≤ ·)) (J'.sort (· ≤ ·)) hlen w340300 w897694
  have hfin : (∃ a ∈ J.sort (· ≤ ·), a ∉ J'.sort (· ≤ ·) ∧
      ∀ b ∈ J'.sort (· ≤ ·), b ∉ J.sort (· ≤ ·) → a < b) ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
    simp only [Finset.mem_sort]
  rw [w702990, w702990]
  exact (w556786 J J').trans (hfin.symm.trans (hA.symm.trans w428092.symm))

theorem w549293 {n : ℕ} :
    Function.Injective (fun J : Finset (Fin n) => _root_.w947660.w836307 J) := by
  intro J J' h
  have w513829 := w697067 J
  have hJ' := w697067 J'
  have h1 : (∑ e ∈ J.image (w469735 n), 2 ^ e) = (∑ e ∈ J'.image (w469735 n), 2 ^ e) := by
    rw [← w513829, ← hJ']
    exact h
  exact Finset.image_injective w624394 (Finset.geomSum_injective (le_refl 2) h1)

end w067216

end w947660
